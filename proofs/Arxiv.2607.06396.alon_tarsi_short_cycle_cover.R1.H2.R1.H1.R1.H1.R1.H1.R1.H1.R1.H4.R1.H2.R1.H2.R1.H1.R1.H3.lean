import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
# Proof of `R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3`: Short Cycle Cover for `[5, 9]` 2-Factor Snarks

We show that every 3-regular, triangle-free, cyclically 4-edge-connected, non-3-edge-colorable graph
on 14 vertices admitting a `[5, 9]` 2-factor has an even-subgraph cover of total length at most
`7/5 · |E(G)|` (at most `29` edges for `|E(G)| = 21`).
-/

namespace Snark59

open Finset SimpleGraph

/- ### 1. Concrete `[5, 9]` 2-factor on `Fin 14`, `Vec18` state, and certificate checker -/

structure V3 (α : Type) where
  a : α
  b : α
  c : α

abbrev Vec18 := V3 (V3 Nat) × V3 (V3 Nat)

def get3 {α : Type} (v : V3 α) : Nat → α
  | 0 => v.a
  | 1 => v.b
  | _ => v.c

def set3 {α : Type} (v : V3 α) : Nat → α → V3 α
  | 0, x => ⟨x, v.b, v.c⟩
  | 1, x => ⟨v.a, x, v.c⟩
  | _, x => ⟨v.a, v.b, x⟩

def getAt (m : Vec18) (x : Nat) : Nat :=
  if Nat.blt x 9 then
    get3 (get3 m.1 (x / 3)) (x % 3)
  else
    let r := x - 9
    get3 (get3 m.2 (r / 3)) (r % 3)

def setAt (m : Vec18) (x v : Nat) : Vec18 :=
  if Nat.blt x 9 then
    let q := x / 3
    let row := get3 m.1 q
    (set3 m.1 q (set3 row (x % 3) v), m.2)
  else
    let r := x - 9
    let q := r / 3
    let row := get3 m.2 q
    (m.1, set3 m.2 q (set3 row (r % 3) v))

def setPair (m : Vec18) (u v : Nat) : Vec18 :=
  setAt (setAt m u v) v u

def mEmpty : Vec18 :=
  let r : V3 Nat := ⟨14, 14, 14⟩
  let h : V3 (V3 Nat) := ⟨r, r, r⟩
  (h, h)

def m0 : Vec18 := setPair mEmpty 0 5

def prevF (x : Nat) : Nat :=
  if Nat.blt x 5 then (if x == 0 then 4 else x - 1)
  else (if x == 5 then 13 else x - 1)

def nextF (x : Nat) : Nat :=
  if Nat.blt x 5 then (if x == 4 then 0 else x + 1)
  else (if x == 13 then 5 else x + 1)

def adjFB (x y : Nat) : Bool :=
  y == prevF x || y == nextF x

def forbidB (x y : Nat) : Bool :=
  x == y || adjFB x y || adjFB (prevF x) y || adjFB (nextF x) y

def createsCross4 (m : Vec18) (u v : Nat) : Bool :=
  if Nat.blt u 5 && Nat.ble 5 v then
    let a0 := getAt m (prevF u)
    let b0 := getAt m (nextF u)
    (Nat.ble 5 a0 && Nat.blt a0 14 && (a0 == prevF v || a0 == nextF v)) ||
    (Nat.ble 5 b0 && Nat.blt b0 14 && (b0 == prevF v || b0 == nextF v))
  else if Nat.blt v 5 && Nat.ble 5 u then
    let a0 := getAt m (prevF v)
    let b0 := getAt m (nextF v)
    (Nat.ble 5 a0 && Nat.blt a0 14 && (a0 == prevF u || a0 == nextF u)) ||
    (Nat.ble 5 b0 && Nat.blt b0 14 && (b0 == prevF u || b0 == nextF u))
  else false

def countCrossPossible (m : Vec18) : Nat :=
  let c (u : Nat) : Nat :=
    let mu := getAt m u
    if mu == 14 || Nat.ble 5 mu then 1 else 0
  c 0 + c 1 + c 2 + c 3 + c 4

def pow3 : Nat → Nat
  | 0 => 1594323
  | 1 => 531441
  | 2 => 177147
  | 3 => 59049
  | 4 => 19683
  | 5 => 6561
  | 6 => 2187
  | 7 => 729
  | 8 => 243
  | 9 => 81
  | 10 => 27
  | 11 => 9
  | 12 => 3
  | _ => 1

def evalChoice (m : Vec18) (p x : Nat) : Nat :=
  let t := (p / pow3 x) % 3
  if t == 0 then prevF x else if t == 1 then nextF x else getAt m x

def checkMatchAt (m : Vec18) (p1 p2 x : Nat) : Bool :=
  let y1 := evalChoice m p1 x
  let y2 := evalChoice m p2 x
  Nat.blt y1 14 && Nat.blt y2 14 &&
    !(y1 == x) && !(y2 == x) && !(y1 == y2) &&
    evalChoice m p1 y1 == x && evalChoice m p2 y2 == x

def checkMatchPair (m : Vec18) (p1 p2 : Nat) : Bool :=
  checkMatchAt m p1 p2 0 && checkMatchAt m p1 p2 1 && checkMatchAt m p1 p2 2 && checkMatchAt m p1 p2 3 && checkMatchAt m p1 p2 4 && checkMatchAt m p1 p2 5 && checkMatchAt m p1 p2 6 && checkMatchAt m p1 p2 7 && checkMatchAt m p1 p2 8 && checkMatchAt m p1 p2 9 && checkMatchAt m p1 p2 10 && checkMatchAt m p1 p2 11 && checkMatchAt m p1 p2 12 && checkMatchAt m p1 p2 13

def pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | 12 => 4096
  | _ => 8192

def bitN (mask x : Nat) : Nat := (mask / pow2 x) % 2
def bitB (mask x : Nat) : Bool := (mask / pow2 x) % 2 == 1

def allAssigned (m : Vec18) : Bool :=
  Nat.blt (getAt m 0) 14 && Nat.blt (getAt m 1) 14 && Nat.blt (getAt m 2) 14 && Nat.blt (getAt m 3) 14 && Nat.blt (getAt m 4) 14 && Nat.blt (getAt m 5) 14 && Nat.blt (getAt m 6) 14 && Nat.blt (getAt m 7) 14 && Nat.blt (getAt m 8) 14 && Nat.blt (getAt m 9) 14 && Nat.blt (getAt m 10) 14 && Nat.blt (getAt m 11) 14 && Nat.blt (getAt m 12) 14 && Nat.blt (getAt m 13) 14

def checkRowAt (m : Vec18) (fm mm x : Nat) : Bool :=
  (bitB mm x == bitB mm (getAt m x)) &&
  ((bitN fm (prevF x) + bitN fm x + bitN mm x) % 2 == 0)

def checkRow (m : Vec18) (fm mm : Nat) : Bool :=
  checkRowAt m fm mm 0 && checkRowAt m fm mm 1 && checkRowAt m fm mm 2 && checkRowAt m fm mm 3 && checkRowAt m fm mm 4 && checkRowAt m fm mm 5 && checkRowAt m fm mm 6 && checkRowAt m fm mm 7 && checkRowAt m fm mm 8 && checkRowAt m fm mm 9 && checkRowAt m fm mm 10 && checkRowAt m fm mm 11 && checkRowAt m fm mm 12 && checkRowAt m fm mm 13

def checkCovAt (f1 m1 f2 m2 f3 m3 f4 m4 x : Nat) : Bool :=
  (bitB f1 x || bitB f2 x || bitB f3 x || bitB f4 x) &&
  (bitB m1 x || bitB m2 x || bitB m3 x || bitB m4 x)

def checkCov (f1 m1 f2 m2 f3 m3 f4 m4 : Nat) : Bool :=
  checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 0 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 1 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 2 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 3 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 4 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 5 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 6 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 7 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 8 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 9 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 10 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 11 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 12 && checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 13

def popN (mask : Nat) : Nat :=
  bitN mask 0 + bitN mask 1 + bitN mask 2 + bitN mask 3 + bitN mask 4 + bitN mask 5 + bitN mask 6 + bitN mask 7 + bitN mask 8 + bitN mask 9 + bitN mask 10 + bitN mask 11 + bitN mask 12 + bitN mask 13

def checkK4 (m : Vec18) (f1 m1 f2 m2 f3 m3 f4 m4 : Nat) : Bool :=
  allAssigned m &&
  checkRow m f1 m1 && checkRow m f2 m2 && checkRow m f3 m3 && checkRow m f4 m4 &&
  checkCov f1 m1 f2 m2 f3 m3 f4 m4 &&
  Nat.ble (2 * (popN f1 + popN f2 + popN f3 + popN f4) +
           (popN m1 + popN m2 + popN m3 + popN m4)) 58

def isCand (m : Vec18) (u v : Nat) : Bool :=
  !(forbidB u v) && getAt m v == 14 && !(createsCross4 m u v)

def validCands (m : Vec18) (u : Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].filter (isCand m u)

inductive Cert where
  | C : Cert
  | M : Nat → Nat → Cert
  | K4 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Cert
  | B : Nat → List Cert → Cert

open Cert

def checkCert : Vec18 → Cert → Bool
  | m, C => Nat.blt (countCrossPossible m) 5
  | m, M p1 p2 => checkMatchPair m p1 p2
  | m, K4 f1 m1 f2 m2 f3 m3 f4 m4 => checkK4 m f1 m1 f2 m2 f3 m3 f4 m4
  | m, B u cs =>
    Nat.blt u 14 && getAt m u == 14 &&
      checkChildren m u (validCands m u) cs
where
  checkChildren (m : Vec18) (u : Nat) : List Nat → List Cert → Bool
    | [], [] => true
    | v :: vs, c :: cs => checkCert (setPair m u v) c && checkChildren m u vs cs
    | _, _ => false

def cert7 : Cert :=
  (B 8 [(B 13 [(M 1563554 3794718),(B 10 [(M 1563689 3794718),(M 1818353 3794718),
  (M 1268004 3797588)]),(B 11 [(M 1563564 3794753),(M 1818228 3794753),(M 1268039 3797463)])]),
  (B 11 [(B 3 [(B 10 [(B 9 [(K4 31 0 97 163 16144 305 5572 15948)])]),(M 1268004 3893438)]),
  (B 10 [(M 1265851 3893448),(M 1268039 3893448)]),(B 3 [(M 671716 4487583),(M 671686 4487583),
  (M 1268004 3893438)])]),(B 2 [(B 13 [(B 4 [(M 2015148 3893168)]),(M 1268039 3795033)]),
  (M 2010160 1268319),(M 2010130 1268319),(B 10 [(M 1563284 3795033),
  (B 3 [(B 9 [(K4 31 0 97 163 15120 3377 5828 15180)])]),(M 1265851 3795033)])]),
  (B 11 [(M 2010445 1268004),(B 2 [(M 2010535 676614),(M 1563569 3794718)]),
  (B 3 [(B 9 [(M 2010535 3895878),(M 1818228 3795128)]),(M 1813615 676704),(M 1268004 3893453)]),
  (M 1266136 3794718)]),(M 1268004 3795023)])

def cert8 : Cert :=
  (B 9 [(B 13 [(M 676704 4680758),(M 1268309 3794718),(B 2 [(B 11 [(M 1818228 3794753),
  (M 1268319 3794753)]),(M 676739 4680768),(M 2010130 676739)])]),(B 13 [(M 1818318 4680758),
  (M 676604 4484028),(M 1268309 3794718),(M 1818318 3794753)]),(M 1262476 3797553),
  (B 2 [(B 11 [(B 4 [(B 10 [(K4 31 0 194 326 16129 291 10856 16024)])]),(M 2012965 4483938),
  (M 2012965 1268319)]),(B 13 [(M 2010160 676709),(M 1268309 3794718)]),(M 2015058 1262581),
  (M 2015048 1262581)]),(B 2 [(B 10 [(B 11 [(M 2012860 677559)]),(M 1818353 3794718),
  (M 1268444 3794718)]),(B 7 [(M 1563689 3794718),(M 1819128 4680893),(M 2010160 1268319),
  (M 2010160 1268414)]),(B 4 [(B 3 []),(M 1818353 3794718),(M 2015058 4484033)]),
  (M 2015153 1262476)])])

def cert9 : Cert :=
  (B 10 [(B 13 [(M 1562474 3794718),(B 2 [(M 1560286 3794718),(B 4 [(M 1819433 3794718)])]),
  (M 1267194 3795023)]),(B 6 [(M 1813330 4683288),(B 7 [(M 1819173 674416),(B 2 [(M 2015058 675331),
  (M 2015048 675331)]),(M 1267194 3896813)]),(M 1813330 3797463),
  (B 8 [(B 2 [(B 7 [(K4 31 0 1538 2566 12737 4707 11432 13784)]),(M 671986 4683293)]),
  (M 1265011 3795033),(M 1267194 3795023)])]),(M 1265041 3794718),
  (B 13 [(B 12 [(B 3 [(B 8 [(K4 31 0 8228 8268 7554 9862 2928 7601)]),(M 1563689 3794718)]),
  (M 2015993 1265011),(M 2015048 1262581)]),(B 2 [(M 2013805 1267194),(B 4 [(M 1267194 3893438)])]),
  (M 1267194 3795023)]),(M 1267194 3794753)])

set_option maxHeartbeats 4000000 in
theorem cert_valid_7 : checkCert (setPair m0 1 7) cert7 = true := by decide

set_option maxHeartbeats 4000000 in
theorem cert_valid_8 : checkCert (setPair m0 1 8) cert8 = true := by decide

set_option maxHeartbeats 4000000 in
theorem cert_valid_9 : checkCert (setPair m0 1 9) cert9 = true := by decide

/- ### 2. Short cycle cover transport and Tait 2-cover from two disjoint perfect matchings -/

def HasShortCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ rows : List (Finset (Sym2 V)),
    (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
    (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧
    5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card

lemma hasShortCover_of_iso {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    {G₁ : SimpleGraph X} {G₂ : SimpleGraph Y}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (h : HasShortCover G₁) : HasShortCover G₂ := by
  classical
  rcases h with ⟨rows, hrows, hcov, hlen⟩
  let fSym : Sym2 X → Sym2 Y := Sym2.map e
  have hfInj : Function.Injective fSym := Sym2.map.injective e.injective
  have hmem_edge : ∀ e0 : Sym2 X, fSym e0 ∈ G₂.edgeFinset ↔ e0 ∈ G₁.edgeFinset := by
    intro e0
    induction e0 using Sym2.ind with
    | _ x y =>
      simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
      exact e.map_adj_iff
  have hedge_card : G₂.edgeFinset.card = G₁.edgeFinset.card := by
    have heq : G₁.edgeFinset.image fSym = G₂.edgeFinset := by
      ext e2
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨e1, he1, rfl⟩; exact (hmem_edge e1).mpr he1
      · intro he2
        let e1 := Sym2.map e.symm e2
        have hfe1 : fSym e1 = e2 := by
          induction e2 using Sym2.ind with | _ x y => simp [e1, fSym]
        refine ⟨e1, (hmem_edge e1).mp (by rwa [hfe1]), hfe1⟩
    rw [← heq, Finset.card_image_of_injective _ hfInj]
  have hcard_filt : ∀ (U : Finset (Sym2 X)) (v : Y),
      ((U.image fSym).filter (v ∈ ·)).card = (U.filter (e.symm v ∈ ·)).card := by
    intro U v
    refine Finset.card_bij (fun e0 _ => Sym2.map e.symm e0) ?_ ?_ ?_
    · intro e0 he0
      simp only [Finset.mem_filter, Finset.mem_image] at he0 ⊢
      rcases he0 with ⟨⟨e', he', rfl⟩, hv⟩
      have hcomp : Sym2.map e.symm (fSym e') = e' := by
        induction e' using Sym2.ind with | _ x y => simp [fSym]
      rw [hcomp]
      refine ⟨he', ?_⟩
      induction e' using Sym2.ind with
      | _ x y =>
        simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
        rcases hv with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
    · intro e₁ _ e₂ _ h0; exact Sym2.map.injective e.symm.injective h0
    · intro e0 he0
      simp only [Finset.mem_filter] at he0
      refine ⟨fSym e0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_image]
        refine ⟨⟨e0, he0.1, rfl⟩, ?_⟩
        induction e0 using Sym2.ind with
        | _ x y =>
          simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he0 ⊢
          rcases he0.2 with h0 | h0
          · exact Or.inl (by rw [← h0]; simp)
          · exact Or.inr (by rw [← h0]; simp)
      · induction e0 using Sym2.ind with | _ x y => simp [fSym]
  refine ⟨rows.map (fun S => S.image fSym), ?_, ?_, ?_⟩
  · intro T hT
    rcases List.mem_map.mp hT with ⟨S, hS, rfl⟩
    refine ⟨?_, ?_⟩
    · intro e2 he2
      rcases Finset.mem_image.mp he2 with ⟨e1, he1, rfl⟩
      exact (hmem_edge e1).mpr ((hrows S hS).1 he1)
    · intro v
      rw [hcard_filt S v]
      exact (hrows S hS).2 (e.symm v)
  · intro e2 he2
    let e1 := Sym2.map e.symm e2
    have hfe1 : fSym e1 = e2 := by
      induction e2 using Sym2.ind with | _ x y => simp [e1, fSym]
    obtain ⟨S, hS, he1S⟩ := hcov e1 ((hmem_edge e1).mp (by rwa [hfe1]))
    exact ⟨S.image fSym, List.mem_map.mpr ⟨S, hS, rfl⟩,
      Finset.mem_image.mpr ⟨e1, he1S, hfe1⟩⟩
  · have hsum : ((rows.map (fun S => S.image fSym)).map Finset.card).sum =
        (rows.map Finset.card).sum := by
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun S _ => Finset.card_image_of_injective S hfInj
    rw [hsum, hedge_card]
    exact hlen

lemma even_cover_of_two_matchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (M₁ M₂ : V → V)
    (hi₁ : Function.Involutive M₁) (hi₂ : Function.Involutive M₂)
    (_hne₁ : ∀ x, M₁ x ≠ x) (hne₂ : ∀ x, M₂ x ≠ x) (hdisj : ∀ x, M₁ x ≠ M₂ x)
    (hadj₁ : ∀ x, G.Adj x (M₁ x)) (hadj₂ : ∀ x, G.Adj x (M₂ x)) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card) := by
  let E₁ : Finset (Sym2 V) := Finset.univ.image (fun x => s(x, M₁ x))
  let E₂ : Finset (Sym2 V) := Finset.univ.image (fun x => s(x, M₂ x))
  have hE₁_sub : E₁ ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact G.mem_edgeFinset.mpr (hadj₁ x)
  have hE₂_sub : E₂ ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact G.mem_edgeFinset.mpr (hadj₂ x)
  have hE₁_filt : ∀ v, E₁.filter (v ∈ ·) = {s(v, M₁ v)} := by
    intro v
    ext e
    simp only [E₁, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hv⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · rfl
      · rw [hi₁ x, Sym2.eq_swap]
    · rintro rfl
      exact ⟨⟨v, rfl⟩, Sym2.mem_mk_left v (M₁ v)⟩
  have hE₂_filt : ∀ v, E₂.filter (v ∈ ·) = {s(v, M₂ v)} := by
    intro v
    ext e
    simp only [E₂, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hv⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · rfl
      · rw [hi₂ x, Sym2.eq_swap]
    · rintro rfl
      exact ⟨⟨v, rfl⟩, Sym2.mem_mk_left v (M₂ v)⟩
  refine ⟨E₁ ∪ E₂, G.edgeFinset \ E₂, Finset.union_subset hE₁_sub hE₂_sub,
    Finset.sdiff_subset, ?_, ?_, ?_⟩
  · ext e
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨h, _⟩)
      · exact hE₁_sub h
      · exact hE₂_sub h
      · exact h
    · intro he
      by_cases h2 : e ∈ E₂
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨he, h2⟩
  · intro v
    have hfilt : (E₁ ∪ E₂).filter (v ∈ ·) = {s(v, M₁ v), s(v, M₂ v)} := by
      rw [Finset.filter_union, hE₁_filt v, hE₂_filt v]
      ext e; simp
    have hne : s(v, M₁ v) ≠ s(v, M₂ v) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hdisj v h2
      · exact (hne₂ v) h1.symm
    rw [hfilt, Finset.card_pair hne]
    exact ⟨1, rfl⟩
  · intro v
    have hfilt : (G.edgeFinset \ E₂).filter (v ∈ ·) =
        (G.edgeFinset.filter (v ∈ ·)) \ (E₂.filter (v ∈ ·)) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    have hsub : E₂.filter (v ∈ ·) ⊆ G.edgeFinset.filter (v ∈ ·) :=
      Finset.filter_subset_filter _ hE₂_sub
    have hinc_card : (G.edgeFinset.filter (v ∈ ·)).card = 3 := by
      have heq : G.edgeFinset.filter (v ∈ ·) = G.incidenceFinset v := by
        ext e
        simp only [Finset.mem_filter, G.mem_incidenceFinset, SimpleGraph.incidenceSet,
          Set.mem_ofPred_eq, G.mem_edgeFinset]
      rw [heq, G.card_incidenceFinset_eq_degree, hdeg v]
    have hsdiff : ((G.edgeFinset.filter (v ∈ ·)) \ (E₂.filter (v ∈ ·))).card +
        (E₂.filter (v ∈ ·)).card = (G.edgeFinset.filter (v ∈ ·)).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hE₂_card : (E₂.filter (v ∈ ·)).card = 1 := by
      rw [hE₂_filt v, Finset.card_singleton]
    rw [hfilt]
    exact ⟨1, by omega⟩

/- ### 3. Explicit Hamiltonian even 2-factor for any crossing 4-cycle -/

lemma prevF_ltN {x : Nat} (hx : x < 14) : prevF x < 14 := by
  simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

lemma nextF_ltN {x : Nat} (hx : x < 14) : nextF x < 14 := by
  simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

def cross4M1 (u : Fin 5) (v : Fin 9) (dir : Bool) (x : Fin 14) : Fin 14 :=
  if hx : x.val < 5 then
    let pos := (x.val + 5 - ((u.val + 1) % 5)) % 5
    if pos = 4 then ⟨5 + v.val, by omega⟩
    else if pos % 2 = 0 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let b0 := x.val - 5
    let pos := if dir then (b0 + 9 - v.val) % 9 else (v.val + 9 - b0) % 9
    if pos = 0 then ⟨u.val, by omega⟩
    else if pos % 2 = 1 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩

def cross4M2 (u : Fin 5) (v : Fin 9) (dir : Bool) (x : Fin 14) : Fin 14 :=
  let v' : Nat := if dir then prevF (5 + v.val) else nextF (5 + v.val)
  if hx : x.val < 5 then
    let pos := (x.val + 5 - ((u.val + 1) % 5)) % 5
    if pos = 0 then ⟨v', by
      dsimp only [v']; split_ifs
      · exact prevF_ltN (by omega)
      · exact nextF_ltN (by omega)⟩
    else if pos % 2 = 1 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let b0 := x.val - 5
    let pos := if dir then (b0 + 9 - v.val) % 9 else (v.val + 9 - b0) % 9
    if pos = 8 then ⟨nextF u.val, nextF_ltN (by omega)⟩
    else if pos % 2 = 0 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩

lemma cross4_matchings_valid :
    ∀ (u : Fin 5) (v : Fin 9) (dir : Bool) (x : Fin 14),
      let M₁ := cross4M1 u v dir
      let M₂ := cross4M2 u v dir
      let v' : Nat := if dir then prevF (5 + v.val) else nextF (5 + v.val)
      M₁ (M₁ x) = x ∧ M₂ (M₂ x) = x ∧ M₁ x ≠ x ∧ M₂ x ≠ x ∧ M₁ x ≠ M₂ x ∧
      (adjFB x.val (M₁ x).val = true ∨
        (x.val = u.val ∧ (M₁ x).val = 5 + v.val) ∨
        (x.val = 5 + v.val ∧ (M₁ x).val = u.val)) ∧
      (adjFB x.val (M₂ x).val = true ∨
        (x.val = nextF u.val ∧ (M₂ x).val = v') ∨
        (x.val = v' ∧ (M₂ x).val = nextF u.val)) := by
  decide

/- ### 4. Soundness of `Vec18`, `evalChoice`, `checkK4`, and `checkCert` -/

lemma adjFB_symm : ∀ x y : Fin 14, adjFB x.val y.val = adjFB y.val x.val := by decide
lemma adjFB_irrefl : ∀ x : Fin 14, adjFB x.val x.val = false := by decide
lemma prevF_adjFB : ∀ x : Fin 14, adjFB x.val (prevF x.val) = true := by decide
lemma nextF_adjFB : ∀ x : Fin 14, adjFB x.val (nextF x.val) = true := by decide
lemma prevF_nextF : ∀ x : Fin 14, prevF (nextF x.val) = x.val := by decide
lemma nextF_prevF : ∀ x : Fin 14, nextF (prevF x.val) = x.val := by decide
lemma prevF_ne_nextF : ∀ x : Fin 14, prevF x.val ≠ nextF x.val := by decide
lemma prevF_ne_self : ∀ x : Fin 14, prevF x.val ≠ x.val := by decide
lemma nextF_ne_self : ∀ x : Fin 14, nextF x.val ≠ x.val := by decide

lemma evalChoice_entry (m : Vec18) (p x : Nat) :
    evalChoice m p x = prevF x ∨ evalChoice m p x = nextF x ∨ evalChoice m p x = getAt m x := by
  unfold evalChoice
  dsimp only
  by_cases h0 : (p / pow3 x % 3 == 0) = true
  · simp [h0]
  · by_cases h1 : (p / pow3 x % 3 == 1) = true
    · simp [h0, h1]
    · simp [h0, h1]

lemma get3_set3 {α : Type} (v : V3 α) (i j : Nat) (hi : i < 3) (hj : j < 3) (x : α) :
    get3 (set3 v i x) j = if j = i then x else get3 v j := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  | i + 3, _ => omega
  | _, j + 3 => omega

lemma getAt_setAt (m : Vec18) (a0 v b0 : Nat) (ha : a0 < 18) (hb : b0 < 18) :
    getAt (setAt m a0 v) b0 = if b0 = a0 then v else getAt m b0 := by
  unfold getAt setAt
  by_cases ha9 : a0 < 9 <;> by_cases hb9 : b0 < 9
  · have ha9' : Nat.blt a0 9 = true := Nat.blt_eq.mpr ha9
    have hb9' : Nat.blt b0 9 = true := Nat.blt_eq.mpr hb9
    simp only [ha9', hb9', ↓reduceIte]
    rw [get3_set3 _ (a0 / 3) (b0 / 3) (by omega) (by omega)]
    by_cases hq : b0 / 3 = a0 / 3
    · rw [if_pos hq, get3_set3 _ (a0 % 3) (b0 % 3) (by omega) (by omega)]
      by_cases hr : b0 % 3 = a0 % 3
      · rw [if_pos hr, if_pos (by omega)]
      · rw [if_neg hr, if_neg (by omega), hq]
    · rw [if_neg hq, if_neg (by omega)]
  · have ha9' : Nat.blt a0 9 = true := Nat.blt_eq.mpr ha9
    have hb9' : Nat.blt b0 9 = false := Bool.eq_false_iff.mpr (fun h => hb9 (Nat.blt_eq.mp h))
    simp only [ha9', hb9', ↓reduceIte, Bool.false_eq_true, if_neg (show b0 ≠ a0 by omega)]
  · have ha9' : Nat.blt a0 9 = false := Bool.eq_false_iff.mpr (fun h => ha9 (Nat.blt_eq.mp h))
    have hb9' : Nat.blt b0 9 = true := Nat.blt_eq.mpr hb9
    simp only [ha9', hb9', ↓reduceIte, Bool.false_eq_true, if_neg (show b0 ≠ a0 by omega)]
  · have ha9' : Nat.blt a0 9 = false := Bool.eq_false_iff.mpr (fun h => ha9 (Nat.blt_eq.mp h))
    have hb9' : Nat.blt b0 9 = false := Bool.eq_false_iff.mpr (fun h => hb9 (Nat.blt_eq.mp h))
    simp only [ha9', hb9', ↓reduceIte, Bool.false_eq_true]
    rw [get3_set3 _ ((a0 - 9) / 3) ((b0 - 9) / 3) (by omega) (by omega)]
    by_cases hq : (b0 - 9) / 3 = (a0 - 9) / 3
    · rw [if_pos hq, get3_set3 _ ((a0 - 9) % 3) ((b0 - 9) % 3) (by omega) (by omega)]
      by_cases hr : (b0 - 9) % 3 = (a0 - 9) % 3
      · rw [if_pos hr, if_pos (by omega)]
      · rw [if_neg hr, if_neg (by omega), hq]
    · rw [if_neg hq, if_neg (by omega)]

lemma getAt_mEmpty (x : Fin 14) : getAt mEmpty x.val = 14 := by
  fin_cases x <;> rfl

def mkGraphRaw (mate : Fin 14 → Fin 14) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : SimpleGraph (Fin 14) where
  Adj u v := adjFB u.val v.val = true ∨ mate u = v
  symm := ⟨fun u v h => by
    rcases h with h | h
    · exact Or.inl (by rwa [adjFB_symm])
    · exact Or.inr (by rw [← h, hinvol u])⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · rw [adjFB_irrefl] at h; exact Bool.false_ne_true h
    · exact hnoFix u h⟩

instance instDecidableRelMkGraphRaw (mate : Fin 14 → Fin 14) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : DecidableRel (mkGraphRaw mate hinvol hnoFix).Adj :=
  fun u v => inferInstanceAs (Decidable (adjFB u.val v.val = true ∨ mate u = v))

structure ValidMate (mate : Fin 14 → Fin 14) : Prop where
  invol : Function.Involutive mate
  noFix : ∀ x, mate x ≠ x
  noF : ∀ x, adjFB x.val (mate x).val = false
  noDist2 : ∀ x y : Fin 14, adjFB x.val y.val = true → adjFB y.val (mate x).val = false
  cross5 : 5 ≤ (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (mate x).val)).card
  noCover : ¬ ∃ S T : Finset (Sym2 (Fin 14)),
    let G := mkGraphRaw mate invol noFix
    S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

def mkGraph {mate : Fin 14 → Fin 14} (hm : ValidMate mate) : SimpleGraph (Fin 14) :=
  mkGraphRaw mate hm.invol hm.noFix

instance instDecidableRelMkGraph {mate : Fin 14 → Fin 14} (hm : ValidMate mate) :
    DecidableRel (mkGraph hm).Adj :=
  instDecidableRelMkGraphRaw mate hm.invol hm.noFix

lemma mkGraph_degree {mate : Fin 14 → Fin 14} (hm : ValidMate mate)
    [DecidableRel (mkGraph hm).Adj] (v : Fin 14) :
    (mkGraph hm).degree v = 3 := by
  let p : Fin 14 := ⟨prevF v.val, prevF_ltN v.isLt⟩
  let q : Fin 14 := ⟨nextF v.val, nextF_ltN v.isLt⟩
  have hpq : p ≠ q := fun h => prevF_ne_nextF v (congrArg Fin.val h)
  have hpm : p ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, prevF_adjFB v] at h1; cases h1
  have hqm : q ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, nextF_adjFB v] at h1; cases h1
  have hnbrs : (mkGraph hm).neighborFinset v = {p, q, mate v} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    change (adjFB v.val w.val = true ∨ mate v = w) ↔ _
    constructor
    · rintro (hadj | hmw)
      · unfold adjFB at hadj
        simp only [Bool.or_eq_true, beq_iff_eq] at hadj
        rcases hadj with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr hmw.symm)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (prevF_adjFB v)
      · exact Or.inl (nextF_adjFB v)
      · exact Or.inr rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbrs,
    Finset.card_insert_of_notMem (by simp [hpq, hpm]),
    Finset.card_pair hqm]

lemma mkGraph_edgeCard {mate : Fin 14 → Fin 14} (hm : ValidMate mate) :
    (mkGraphRaw mate hm.invol hm.noFix).edgeFinset.card = 21 := by
  have h := (mkGraphRaw mate hm.invol hm.noFix).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin 14, (mkGraphRaw mate hm.invol hm.noFix).degree v = 3 :=
    fun v => mkGraph_degree hm v
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

lemma ValidMate.forbidB_false {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (x : Fin 14) :
    forbidB x.val (mate x).val = false := by
  unfold forbidB
  have h1 : (x.val == (mate x).val) = false := beq_false_of_ne (fun h => hm.noFix x (Fin.ext h.symm))
  have h2 : adjFB x.val (mate x).val = false := hm.noF x
  have h3 : adjFB (prevF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨prevF x.val, prevF_ltN x.isLt⟩ (prevF_adjFB x)
  have h4 : adjFB (nextF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨nextF x.val, nextF_ltN x.isLt⟩ (nextF_adjFB x)
  simp [h1, h2, h3, h4]

def Agrees (mate : Fin 14 → Fin 14) (m : Vec18) : Prop :=
  (∀ x : Fin 14, getAt m x.val = 14 ∨ getAt m x.val = (mate x).val) ∧
  (∀ x y : Fin 14, getAt m x.val = y.val → getAt m y.val = x.val)

lemma agrees_setPair {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (u : Fin 14) :
    Agrees mate (setPair m u.val (mate u).val) := by
  have hget : ∀ x : Fin 14, getAt (setPair m u.val (mate u).val) x.val =
      if x = mate u then u.val else if x = u then (mate u).val else getAt m x.val := by
    intro x
    unfold setPair
    rw [getAt_setAt _ (mate u).val u.val x.val (by have := (mate u).isLt; omega) (by have := x.isLt; omega)]
    by_cases h1 : x = mate u
    · subst h1; simp
    · have h1v : x.val ≠ (mate u).val := fun hv => h1 (Fin.ext hv)
      rw [if_neg h1v, if_neg h1]
      rw [getAt_setAt m u.val (mate u).val x.val (by have := u.isLt; omega) (by have := x.isLt; omega)]
      by_cases h2 : x = u
      · subst h2; simp
      · have h2v : x.val ≠ u.val := fun hv => h2 (Fin.ext hv)
        rw [if_neg h2v, if_neg h2]
  refine ⟨?_, ?_⟩
  · intro x
    rw [hget x]
    split_ifs with h1 h2
    · subst h1; exact Or.inr (by rw [hm.invol u])
    · subst h2; exact Or.inr rfl
    · exact hag.1 x
  · intro x y hxy
    rw [hget x] at hxy
    rw [hget y]
    split_ifs at hxy with hx1 hx2
    · subst hx1
      have hyu : y = u := Fin.ext hxy.symm
      subst hyu
      rw [if_neg (hm.noFix y).symm, if_pos rfl]
    · subst hx2
      have hym : y = mate x := Fin.ext hxy.symm
      subst hym
      rw [if_pos rfl]
    · have hy1 : y ≠ mate u := by
        intro h; subst h
        have := hag.2 x (mate u) hxy
        have hmu := hag.1 (mate u)
        rw [this, hm.invol u] at hmu
        rcases hmu with hN | hxu
        · exact absurd hN (by omega)
        · exact hx2 (Fin.ext hxu)
      have hy2 : y ≠ u := by
        intro h
        rw [h] at hxy
        have hsym := hag.2 x u hxy
        have hu := hag.1 u
        rw [hsym] at hu
        rcases hu with hN | hxm
        · exact absurd hN (by omega)
        · exact hx1 (Fin.ext hxm)
      rw [if_neg hy1, if_neg hy2]
      exact hag.2 x y hxy

lemma agrees_m0 {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (h0 : mate 0 = 5) :
    Agrees mate m0 := by
  have hemp : Agrees mate mEmpty := by
    refine ⟨fun x => Or.inl (getAt_mEmpty x), fun x y hxy => ?_⟩
    rw [getAt_mEmpty x] at hxy
    have := y.isLt
    omega
  have h := agrees_setPair hm hemp 0
  simpa [m0, h0] using h

lemma cross4_contradiction {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (u : Fin 5)
    (hmuA : 5 ≤ (mate ⟨u.val, by omega⟩).val)
    (_hmu2A : 5 ≤ (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val)
    (hadj : (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = prevF (mate ⟨u.val, by omega⟩).val ∨
            (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = nextF (mate ⟨u.val, by omega⟩).val) :
    False := by
  let uN : Fin 14 := ⟨u.val, by omega⟩
  have hmuA' : 5 ≤ (mate uN).val := hmuA
  let u2 : Fin 14 := ⟨nextF u.val, nextF_ltN (by omega)⟩
  let v : Fin 9 := ⟨(mate uN).val - 5, by omega⟩
  have hv_eq : 5 + v.val = (mate uN).val := by dsimp only [v]; omega
  let dir : Bool := decide ((mate u2).val = prevF (mate uN).val)
  have hdir_eq : (mate u2).val = if dir then prevF (5 + v.val) else nextF (5 + v.val) := by
    rw [hv_eq]
    dsimp only [dir]
    rcases hadj with hp | hn
    · rw [if_pos (decide_eq_true hp)]; exact hp
    · by_cases hp : (mate u2).val = prevF (mate uN).val
      · rw [if_pos (decide_eq_true hp)]; exact hp
      · rw [if_neg (by simp [hp])]; exact hn
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm)
    (cross4M1 u v dir) (cross4M2 u v dir) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact (cross4_matchings_valid u v dir x).1
  · intro x; exact (cross4_matchings_valid u v dir x).2.1
  · intro x; exact (cross4_matchings_valid u v dir x).2.2.1
  · intro x; exact (cross4_matchings_valid u v dir x).2.2.2.1
  · intro x; exact (cross4_matchings_valid u v dir x).2.2.2.2.1
  · intro x
    rcases (cross4_matchings_valid u v dir x).2.2.2.2.2.1 with hf | ⟨hx, hm1⟩ | ⟨hx, hm1⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = uN := Fin.ext hx
      rw [hm1, hxu, hv_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate uN := Fin.ext (by rw [hx, hv_eq])
      rw [hm1, hxm, hm.invol uN]
  · intro x
    rcases (cross4_matchings_valid u v dir x).2.2.2.2.2.2 with hf | ⟨hx, hm2⟩ | ⟨hx, hm2⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = u2 := Fin.ext hx
      rw [hm2, hxu, ← hdir_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate u2 := Fin.ext (by rw [hx, ← hdir_eq])
      rw [hm2, hxm, hm.invol u2]

lemma not_createsCross4 {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (u : Fin 14) : createsCross4 m u.val (mate u).val = false := by
  by_contra h
  have htrue : createsCross4 m u.val (mate u).val = true := Bool.eq_true_of_not_eq_false h
  have hhelper : ∀ (x : Fin 14), x.val < 5 → 5 ≤ (mate x).val →
      ((let a0 := getAt m (prevF x.val)
        let b0 := getAt m (nextF x.val)
        (5 ≤ a0 ∧ a0 < 14 ∧ (a0 = prevF (mate x).val ∨ a0 = nextF (mate x).val)) ∨
        (5 ≤ b0 ∧ b0 < 14 ∧ (b0 = prevF (mate x).val ∨ b0 = nextF (mate x).val)))) → False := by
    intro x hxA hmxA hcond
    rcases hcond with ⟨hAa, hNa, hadja⟩ | ⟨hAb, hNb, hadjb⟩
    · let px : Fin 5 := ⟨prevF x.val, by simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega⟩
      have hnpx : nextF px.val = x.val := nextF_prevF x
      have hpa : getAt m px.val = (mate ⟨px.val, by omega⟩).val := by
        rcases hag.1 ⟨px.val, by omega⟩ with hN | heq
        · dsimp only [px] at hN; omega
        · exact heq
      have heqx : (⟨nextF px.val, nextF_ltN (by omega)⟩ : Fin 14) = x := Fin.ext hnpx
      have hsym : (mate x).val = prevF (mate ⟨px.val, by omega⟩).val ∨
                  (mate x).val = nextF (mate ⟨px.val, by omega⟩).val := by
        have hfb : adjFB (mate x).val (mate ⟨px.val, by omega⟩).val = true := by
          unfold adjFB
          simp only [Bool.or_eq_true, beq_iff_eq]
          rw [← hpa]
          exact hadja
        rw [adjFB_symm] at hfb
        unfold adjFB at hfb
        simpa [Bool.or_eq_true, beq_iff_eq] using hfb
      exact cross4_contradiction hm px (by rw [← hpa]; exact hAa) (by rw [heqx]; exact hmxA)
        (by rw [heqx]; exact hsym)
    · let ux : Fin 5 := ⟨x.val, hxA⟩
      let nx : Fin 14 := ⟨nextF x.val, nextF_ltN x.isLt⟩
      have hnb : getAt m nx.val = (mate nx).val := by
        rcases hag.1 nx with hN | heq
        · dsimp only [nx] at hN; omega
        · exact heq
      exact cross4_contradiction hm ux hmxA (by rw [← hnb]; exact hAb)
        (by rw [← hnb]; exact hadjb)
  unfold createsCross4 at htrue
  split_ifs at htrue with h1 h2
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    exact hhelper u h1.1 h1.2 (by
      rcases htrue with ⟨⟨hAa, hNa⟩, ha0⟩ | ⟨⟨hAb, hNb⟩, hb0⟩
      · exact Or.inl ⟨hAa, hNa, ha0⟩
      · exact Or.inr ⟨hAb, hNb, hb0⟩)
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    have hmu := hhelper (mate u) h2.1 (by rw [hm.invol u]; exact h2.2)
    rw [hm.invol u] at hmu
    exact hmu (by
      rcases htrue with ⟨⟨hAa, hNa⟩, ha0⟩ | ⟨⟨hAb, hNb⟩, hb0⟩
      · exact Or.inl ⟨hAa, hNa, ha0⟩
      · exact Or.inr ⟨hAb, hNb, hb0⟩)

lemma not_checkMatchPair {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (p1 p2 : Nat) : checkMatchPair m p1 p2 = false := by
  by_contra h
  have htrue : checkMatchPair m p1 p2 = true := Bool.eq_true_of_not_eq_false h
  unfold checkMatchPair at htrue
  have hall : ∀ x : Fin 14, checkMatchAt m p1 p2 x.val = true := by
    simp only [Bool.and_eq_true] at htrue
    rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
    intro x
    fin_cases x <;> assumption
  have hspec : ∀ x : Fin 14,
      evalChoice m p1 x.val < 14 ∧ evalChoice m p2 x.val < 14 ∧
      evalChoice m p1 x.val ≠ x.val ∧ evalChoice m p2 x.val ≠ x.val ∧
      evalChoice m p1 x.val ≠ evalChoice m p2 x.val ∧
      evalChoice m p1 (evalChoice m p1 x.val) = x.val ∧
      evalChoice m p2 (evalChoice m p2 x.val) = x.val := by
    intro x
    have hx := hall x
    unfold checkMatchAt at hx
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq] at hx
    rcases hx with ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  let M₁ : Fin 14 → Fin 14 := fun x => ⟨evalChoice m p1 x.val, (hspec x).1⟩
  let M₂ : Fin 14 → Fin 14 := fun x => ⟨evalChoice m p2 x.val, (hspec x).2.1⟩
  have hadj : ∀ (p : Nat) (x : Fin 14) (hy : evalChoice m p x.val < 14),
      (mkGraph hm).Adj x ⟨evalChoice m p x.val, hy⟩ := by
    intro p x hy
    rcases evalChoice_entry m p x.val with hpr | hnx | hmt
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hpr]; exact prevF_adjFB x
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hnx]; exact nextF_adjFB x
    · right
      rcases hag.1 x with hN | heq
      · omega
      · exact Fin.ext (by rw [← heq, ← hmt])
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm) M₁ M₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.1
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.2
  · intro x h; exact (hspec x).2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.2.1 (congrArg Fin.val h)
  · intro x; exact hadj p1 x (hspec x).1
  · intro x; exact hadj p2 x (hspec x).2.1

lemma crossCount_le_possible {mate : Fin 14 → Fin 14} {m : Vec18} (hag : Agrees mate m) :
    (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (mate x).val)).card ≤
      countCrossPossible m := by
  let f : Fin 5 → Nat := fun u =>
    let mu := getAt m u.val
    if mu == 14 || Nat.ble 5 mu then 1 else 0
  have hsum : countCrossPossible m = ∑ u : Fin 5, f u := by
    unfold countCrossPossible
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, f, add_zero]
    norm_num
    omega
  rw [hsum]
  let g : Fin 5 → Nat := fun u =>
    if 5 ≤ (mate ⟨u.val, by omega⟩).val then 1 else 0
  have hcard : (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (mate x).val)).card =
      ∑ u : Fin 5, g u := by
    have h1 : ∑ u : Fin 5, g u = (Finset.univ.filter (fun u : Fin 5 => 5 ≤ (mate ⟨u.val, by omega⟩).val)).card := by
      simp [g]
    rw [h1]
    refine Finset.card_bij (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2.1⟩ : Fin 5)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    · intro x₁ _ x₂ _ h
      exact Fin.ext (congrArg (fun z : Fin 5 => z.val) h)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨⟨u.val, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u.isLt, hu⟩
  rw [hcard]
  refine Finset.sum_le_sum fun u _ => ?_
  dsimp only [g, f]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    have h2' : ¬ (getAt m u.val = 14 ∨ 5 ≤ getAt m u.val) := by
      simpa [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h2
    rcases hag.1 ⟨u.val, by omega⟩ with hN | heq
    · exact h2' (Or.inl hN)
    · exact h2' (Or.inr (by rw [heq]; exact h1))
  · exact Nat.zero_le _
  · exact le_rfl

/- ### 4b. Soundness of `checkK4` (`K4` 4-even-subgraph cover leaf) -/

lemma bitN_eq_ite (mask x : Nat) : bitN mask x = if bitB mask x = true then 1 else 0 := by
  unfold bitN bitB
  have hlt : (mask / pow2 x) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h : (mask / pow2 x) % 2 = 1
  · simp [h]
  · simp [h]; omega

lemma card_filter_bitB (mask : Nat) :
    (Finset.univ.filter (fun x : Fin 14 => bitB mask x = true)).card = popN mask := by
  have h1 : (Finset.univ.filter (fun x : Fin 14 => bitB mask x = true)).card =
      ∑ x : Fin 14, bitN mask x.val := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => (bitN_eq_ite mask x.val).symm
  rw [h1]
  unfold popN
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  norm_num
  omega

def rowEdges (mate : Fin 14 → Fin 14) (fm mm : Nat) : Finset (Sym2 (Fin 14)) :=
  ((Finset.univ : Finset (Fin 14)).filter (fun x => bitB fm x.val = true)).image
    (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 14))) ∪
  ((Finset.univ : Finset (Fin 14)).filter (fun x => bitB mm x.val = true)).image
    (fun x => s(x, mate x))

lemma rowEdges_props {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hall : ∀ x : Fin 14, getAt m x.val = (mate x).val)
    (fm mm : Nat) (hrow : checkRow m fm mm = true) :
    let G := mkGraphRaw mate hm.invol hm.noFix
    let S := rowEdges mate fm mm
    S ⊆ G.edgeFinset ∧
    (∀ v : Fin 14, Even (S.filter (v ∈ ·)).card) ∧
    2 * S.card ≤ 2 * popN fm + popN mm := by
  have hrowAt : ∀ x : Fin 14, checkRowAt m fm mm x.val = true := by
    unfold checkRow at hrow
    simp only [Bool.and_eq_true] at hrow
    rcases hrow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
    intro x
    fin_cases x <;> assumption
  have hsymm : ∀ x : Fin 14, bitB mm x.val = bitB mm (mate x).val := by
    intro x
    have hx := hrowAt x
    unfold checkRowAt at hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    rw [hall x] at hx
    exact hx.1
  have heven_deg : ∀ x : Fin 14, (bitN fm (prevF x.val) + bitN fm x.val + bitN mm x.val) % 2 = 0 := by
    intro x
    have hx := hrowAt x
    unfold checkRowAt at hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    exact hx.2
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [rowEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at he
    rcases he with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩
    · exact SimpleGraph.mem_edgeFinset.mpr (Or.inl (nextF_adjFB x))
    · exact SimpleGraph.mem_edgeFinset.mpr (Or.inr rfl)
  · intro v
    let p : Fin 14 := ⟨prevF v.val, prevF_ltN v.isLt⟩
    let q : Fin 14 := ⟨nextF v.val, nextF_ltN v.isLt⟩
    let ep : Sym2 (Fin 14) := s(p, v)
    let eq_ : Sym2 (Fin 14) := s(v, q)
    let em : Sym2 (Fin 14) := s(v, mate v)
    have hp_ne_v : p ≠ v := fun h => prevF_ne_self v (congrArg Fin.val h)
    have hp_ne_q : p ≠ q := fun h => prevF_ne_nextF v (congrArg Fin.val h)
    have hp_ne_m : p ≠ mate v := by
      intro h; have h1 := hm.noF v; rw [← h, prevF_adjFB v] at h1; cases h1
    have hq_ne_m : q ≠ mate v := by
      intro h; have h1 := hm.noF v; rw [← h, nextF_adjFB v] at h1; cases h1
    have hep_eq : ep ≠ eq_ := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hp_ne_v h1
      · exact hp_ne_q h1
    have hep_em : ep ≠ em := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hp_ne_v h1
      · exact hp_ne_m h1
    have heq_em : eq_ ≠ em := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hq_ne_m h2
      · exact (hm.noFix v).symm h1
    let Sp : Finset (Sym2 (Fin 14)) := if bitB fm p.val = true then {ep} else ∅
    let Sq : Finset (Sym2 (Fin 14)) := if bitB fm v.val = true then {eq_} else ∅
    let Sm : Finset (Sym2 (Fin 14)) := if bitB mm v.val = true then {em} else ∅
    have hfilt : (rowEdges mate fm mm).filter (v ∈ ·) = Sp ∪ Sq ∪ Sm := by
      ext e
      simp only [rowEdges, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Sp, Sq, Sm]
      constructor
      · rintro ⟨⟨x, hfx, rfl⟩ | ⟨x, hmx, rfl⟩, hv⟩
        · rcases Sym2.mem_iff.mp hv with rfl | hvn
          · left; right; rw [if_pos hfx]; exact Finset.mem_singleton_self _
          · have hxp : x = p := Fin.ext (by
              have := congrArg Fin.val hvn
              dsimp only at this
              rw [← prevF_nextF x, ← this])
            have hnxp : (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 14) = v := Fin.ext (by
              rw [hxp]; exact nextF_prevF v)
            subst hxp
            left; left; rw [if_pos hfx]
            change s(p, ⟨nextF p.val, nextF_ltN p.isLt⟩) ∈ {ep}
            rw [hnxp]; exact Finset.mem_singleton_self _
        · rcases Sym2.mem_iff.mp hv with rfl | hvm
          · right; rw [if_pos hmx]; exact Finset.mem_singleton_self _
          · have hxm : x = mate v := by rw [hvm, hm.invol x]
            have hmv : bitB mm v.val = true := by rw [hsymm v, ← hxm]; exact hmx
            right; rw [if_pos hmv]
            rw [hxm, hm.invol v, Sym2.eq_swap]
            exact Finset.mem_singleton_self _
      · rintro ((hp_mem | hq_mem) | hm_mem)
        · split_ifs at hp_mem with hfp
          · rw [Finset.mem_singleton.mp hp_mem]
            have hnpv : (⟨nextF p.val, nextF_ltN p.isLt⟩ : Fin 14) = v := Fin.ext (nextF_prevF v)
            refine ⟨Or.inl ⟨p, hfp, by change s(p, _) = s(p, v); rw [hnpv]⟩, Sym2.mem_mk_right p v⟩
          · cases hp_mem
        · split_ifs at hq_mem with hfv
          · rw [Finset.mem_singleton.mp hq_mem]
            exact ⟨Or.inl ⟨v, hfv, rfl⟩, Sym2.mem_mk_left v q⟩
          · cases hq_mem
        · split_ifs at hm_mem with hmv
          · rw [Finset.mem_singleton.mp hm_mem]
            exact ⟨Or.inr ⟨v, hmv, rfl⟩, Sym2.mem_mk_left v (mate v)⟩
          · cases hm_mem
    have hdpq : Disjoint Sp Sq := by
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      have he1 : e = ep := by dsimp only [Sp] at h1; split_ifs at h1; exact Finset.mem_singleton.mp h1; cases h1
      have he2 : e = eq_ := by dsimp only [Sq] at h2; split_ifs at h2; exact Finset.mem_singleton.mp h2; cases h2
      exact hep_eq (he1.symm.trans he2)
    have hdpqm : Disjoint (Sp ∪ Sq) Sm := by
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      have he2 : e = em := by dsimp only [Sm] at h2; split_ifs at h2; exact Finset.mem_singleton.mp h2; cases h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · have he1 : e = ep := by dsimp only [Sp] at h1; split_ifs at h1; exact Finset.mem_singleton.mp h1; cases h1
        exact hep_em (he1.symm.trans he2)
      · have he1 : e = eq_ := by dsimp only [Sq] at h1; split_ifs at h1; exact Finset.mem_singleton.mp h1; cases h1
        exact heq_em (he1.symm.trans he2)
    have hcard_eq : ((rowEdges mate fm mm).filter (v ∈ ·)).card =
        bitN fm (prevF v.val) + bitN fm v.val + bitN mm v.val := by
      rw [hfilt, Finset.card_union_of_disjoint hdpqm, Finset.card_union_of_disjoint hdpq]
      have hc1 : Sp.card = bitN fm (prevF v.val) := by
        dsimp only [Sp, p]; rw [bitN_eq_ite]; split_ifs <;> simp
      have hc2 : Sq.card = bitN fm v.val := by
        dsimp only [Sq]; rw [bitN_eq_ite]; split_ifs <;> simp
      have hc3 : Sm.card = bitN mm v.val := by
        dsimp only [Sm]; rw [bitN_eq_ite]; split_ifs <;> simp
      rw [hc1, hc2, hc3]
    rw [hcard_eq]
    exact Nat.even_iff.mpr (heven_deg v)
  · let Fset := (Finset.univ : Finset (Fin 14)).filter (fun x => bitB fm x.val = true)
    let Mset := (Finset.univ : Finset (Fin 14)).filter (fun x => bitB mm x.val = true)
    have hFcard : (Fset.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 14)))).card ≤
        popN fm := by
      rw [← card_filter_bitB fm]
      exact Finset.card_image_le
    let Mlo := Mset.filter (fun x : Fin 14 => x.val < (mate x).val)
    let Mhi := Mset.filter (fun x : Fin 14 => (mate x).val < x.val)
    have hMpart : Mlo.card + Mhi.card = Mset.card := by
      have hdisj : Disjoint Mlo Mhi := Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Mlo, Mhi, Finset.mem_filter] at h1 h2; omega
      have hunion : Mlo ∪ Mhi = Mset := by
        ext x
        simp only [Mlo, Mhi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          have hne : x.val ≠ (mate x).val := fun h => hm.noFix x (Fin.ext h.symm)
          by_cases hlt : x.val < (mate x).val
          · exact Or.inl ⟨hx, hlt⟩
          · exact Or.inr ⟨hx, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hMbij : Mlo.card = Mhi.card := by
      refine Finset.card_bij (fun x _ => mate x) ?_ ?_ ?_
      · intro x hx
        simp only [Mlo, Mhi, Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨by rw [← hsymm x]; exact hx.1, by rw [hm.invol x]; exact hx.2⟩
      · intro x₁ _ x₂ _ h; exact hm.invol.injective h
      · intro y hy
        simp only [Mhi, Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨mate y, ?_, hm.invol y⟩
        simp only [Mlo, Mset, Finset.mem_filter, Finset.mem_univ, true_and, hm.invol y]
        exact ⟨by rw [← hsymm y]; exact hy.1, hy.2⟩
    have hMsub : Mset.image (fun x => s(x, mate x)) ⊆ Mlo.image (fun x => s(x, mate x)) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
      have hne : x.val ≠ (mate x).val := fun h => hm.noFix x (Fin.ext h.symm)
      by_cases hlt : x.val < (mate x).val
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩, rfl⟩
      · refine Finset.mem_image.mpr ⟨mate x, ?_, by rw [hm.invol x, Sym2.eq_swap]⟩
        simp only [Mlo, Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨by rw [← hsymm x]; exact hx, by rw [hm.invol x]; omega⟩
    have hMcard : 2 * (Mset.image (fun x => s(x, mate x))).card ≤ popN mm := by
      have h1 : (Mset.image (fun x => s(x, mate x))).card ≤ Mlo.card :=
        le_trans (Finset.card_le_card hMsub) Finset.card_image_le
      have h2 : Mset.card = popN mm := card_filter_bitB mm
      omega
    have hunion_le : (rowEdges mate fm mm).card ≤
        (Fset.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 14)))).card +
        (Mset.image (fun x => s(x, mate x))).card :=
      Finset.card_union_le _ _
    omega

lemma cover_of_checkK4 {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (f1 m1 f2 m2 f3 m3 f4 m4 : Nat)
    (hchk : checkK4 m f1 m1 f2 m2 f3 m3 f4 m4 = true) :
    HasShortCover (mkGraphRaw mate hm.invol hm.noFix) := by
  unfold checkK4 at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hallB, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hcov⟩, hsum⟩
  have hall : ∀ x : Fin 14, getAt m x.val = (mate x).val := by
    have hlt : ∀ x : Fin 14, getAt m x.val < 14 := by
      unfold allAssigned at hallB
      simp only [Bool.and_eq_true, Nat.blt_eq] at hallB
      rcases hallB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
      intro x; fin_cases x <;> assumption
    intro x
    rcases hag.1 x with hN | heq
    · have := hlt x; omega
    · exact heq
  have hp1 := rowEdges_props hm hall f1 m1 hr1
  have hp2 := rowEdges_props hm hall f2 m2 hr2
  have hp3 := rowEdges_props hm hall f3 m3 hr3
  have hp4 := rowEdges_props hm hall f4 m4 hr4
  have hcovAt : ∀ x : Fin 14, checkCovAt f1 m1 f2 m2 f3 m3 f4 m4 x.val = true := by
    unfold checkCov at hcov
    simp only [Bool.and_eq_true] at hcov
    rcases hcov with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
    intro x; fin_cases x <;> assumption
  let S1 := rowEdges mate f1 m1
  let S2 := rowEdges mate f2 m2
  let S3 := rowEdges mate f3 m3
  let S4 := rowEdges mate f4 m4
  refine ⟨[S1, S2, S3, S4], ?_, ?_, ?_⟩
  · intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact ⟨hp1.1, hp1.2.1⟩
    · exact ⟨hp2.1, hp2.2.1⟩
    · exact ⟨hp3.1, hp3.2.1⟩
    · exact ⟨hp4.1, hp4.2.1⟩
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : adjFB x.val y.val = true ∨ mate x = y := SimpleGraph.mem_edgeFinset.mp he
      rcases hadj with hfb | hmt
      · unfold adjFB at hfb
        simp only [Bool.or_eq_true, beq_iff_eq] at hfb
        rcases hfb with hpr | hnx
        · have hab : (⟨nextF y.val, nextF_ltN y.isLt⟩ : Fin 14) = x := Fin.ext (by
            dsimp only; rw [hpr]; exact nextF_prevF x)
          have hcb := hcovAt y
          unfold checkCovAt at hcb
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hcb
          have hmemF : ∀ fm mm, bitB fm y.val = true → s(x, y) ∈ rowEdges mate fm mm := by
            intro fm mm hbit
            rw [Sym2.eq_swap]
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, ?_, by rw [hab]⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩
          rcases hcb.1 with ((h | h) | h) | h
          · exact ⟨S1, by simp, hmemF f1 m1 h⟩
          · exact ⟨S2, by simp, hmemF f2 m2 h⟩
          · exact ⟨S3, by simp, hmemF f3 m3 h⟩
          · exact ⟨S4, by simp, hmemF f4 m4 h⟩
        · have hba : (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 14) = y := Fin.ext hnx.symm
          have hca := hcovAt x
          unfold checkCovAt at hca
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hca
          have hmemF : ∀ fm mm, bitB fm x.val = true → s(x, y) ∈ rowEdges mate fm mm := by
            intro fm mm hbit
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, ?_, by rw [hba]⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩
          rcases hca.1 with ((h | h) | h) | h
          · exact ⟨S1, by simp, hmemF f1 m1 h⟩
          · exact ⟨S2, by simp, hmemF f2 m2 h⟩
          · exact ⟨S3, by simp, hmemF f3 m3 h⟩
          · exact ⟨S4, by simp, hmemF f4 m4 h⟩
      · have hca := hcovAt x
        unfold checkCovAt at hca
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hca
        have hmemM : ∀ fm mm, bitB mm x.val = true → s(x, y) ∈ rowEdges mate fm mm := by
          intro fm mm hbit
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, ?_, by rw [hmt]⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩
        rcases hca.2 with ((h | h) | h) | h
        · exact ⟨S1, by simp, hmemM f1 m1 h⟩
        · exact ⟨S2, by simp, hmemM f2 m2 h⟩
        · exact ⟨S3, by simp, hmemM f3 m3 h⟩
        · exact ⟨S4, by simp, hmemM f4 m4 h⟩
  · have hE := mkGraph_edgeCard hm
    have hs1 : 2 * S1.card ≤ 2 * popN f1 + popN m1 := hp1.2.2
    have hs2 : 2 * S2.card ≤ 2 * popN f2 + popN m2 := hp2.2.2
    have hs3 : 2 * S3.card ≤ 2 * popN f3 + popN m3 := hp3.2.2
    have hs4 : 2 * S4.card ≤ 2 * popN f4 + popN m4 := hp4.2.2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hE]
    omega

lemma checkCert_sound {mate : Fin 14 → Fin 14} (hm : ValidMate mate) :
    ∀ (t : Cert) (m : Vec18), Agrees mate m → checkCert m t = true →
      HasShortCover (mkGraphRaw mate hm.invol hm.noFix)
  | C, m, hag, hchk => by
    exfalso
    unfold checkCert at hchk
    simp only [Nat.blt_eq] at hchk
    have := crossCount_le_possible hag
    have := hm.cross5
    omega
  | M p1 p2, m, hag, hchk => by
    exfalso
    unfold checkCert at hchk
    rw [not_checkMatchPair hm hag p1 p2] at hchk
    cases hchk
  | K4 f1 m1 f2 m2 f3 m3 f4 m4, m, hag, hchk => by
    unfold checkCert at hchk
    exact cover_of_checkK4 hm hag f1 m1 f2 m2 f3 m3 f4 m4 hchk
  | B u cs, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨huN, hmuN⟩, hch⟩
    let uFin : Fin 14 := ⟨u, huN⟩
    let vFin : Fin 14 := mate uFin
    have hv_cand : isCand m u vFin.val = true := by
      unfold isCand
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      refine ⟨⟨hm.forbidB_false uFin, ?_⟩, not_createsCross4 hm hag uFin⟩
      rcases hag.1 vFin with hN | heq
      · exact hN
      · exfalso
        have hsym := hag.2 vFin uFin (by rw [heq, hm.invol uFin])
        dsimp only [uFin] at hsym
        have := vFin.isLt
        omega
    have hv_mem : vFin.val ∈ validCands m u := by
      unfold validCands
      rw [List.mem_filter]
      refine ⟨?_, hv_cand⟩
      have hN := vFin.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hrec : ∀ (vs : List Nat) (ts : List Cert),
        (∀ c ∈ ts, ∀ m', Agrees mate m' → checkCert m' c = true →
          HasShortCover (mkGraphRaw mate hm.invol hm.noFix)) →
        checkCert.checkChildren m u vs ts = true →
        vFin.val ∈ vs → HasShortCover (mkGraphRaw mate hm.invol hm.noFix) := by
      intro vs
      induction vs with
      | nil => intro _ _ _ hmem; cases hmem
      | cons w ws ih =>
        intro ts hts hcc hmem
        cases ts with
        | nil => simp [checkCert.checkChildren] at hcc
        | cons c cs' =>
          simp only [checkCert.checkChildren, Bool.and_eq_true] at hcc
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hts c (List.mem_cons_self ..) (setPair m u vFin.val)
              (agrees_setPair hm hag uFin) hcc.1
          · exact ih cs' (fun c' hc' => hts c' (List.mem_cons_of_mem c hc')) hcc.2 hmem'
    exact hrec (validCands m u) cs (fun c _ => checkCert_sound hm c) hch hv_mem

/- ### 5. Dihedral automorphisms of `F₀` on `Fin 14` -/

def rotA (r : Fin 5) (x : Fin 14) : Fin 14 :=
  if h : x.val < 5 then ⟨(x.val + r.val) % 5, by omega⟩ else x

def rotB (s : Fin 9) (x : Fin 14) : Fin 14 :=
  if h : x.val < 5 then x else ⟨5 + ((x.val - 5) + s.val) % 9, by omega⟩

def flipB (x : Fin 14) : Fin 14 :=
  if h : x.val < 5 then x else ⟨5 + (9 - (x.val - 5)) % 9, by omega⟩

lemma rotA_props : ∀ r : Fin 5,
    (∀ x y : Fin 14, rotA r x = rotA r y → x = y) ∧
    (∀ x y : Fin 14, adjFB (rotA r x).val (rotA r y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (rotA r x).val < 5 ↔ x.val < 5) := by decide

lemma rotB_props : ∀ s : Fin 9,
    (∀ x y : Fin 14, rotB s x = rotB s y → x = y) ∧
    (∀ x y : Fin 14, adjFB (rotB s x).val (rotB s y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (rotB s x).val < 5 ↔ x.val < 5) := by decide

lemma flipB_props :
    (∀ x y : Fin 14, flipB x = flipB y → x = y) ∧
    (∀ x y : Fin 14, adjFB (flipB x).val (flipB y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (flipB x).val < 5 ↔ x.val < 5) := by decide

lemma validMate_conj {mate : Fin 14 → Fin 14} (hm : ValidMate mate)
    (σ : Fin 14 ≃ Fin 14)
    (hF : ∀ x y : Fin 14, adjFB (σ x).val (σ y).val = adjFB x.val y.val)
    (hA : ∀ x : Fin 14, (σ x).val < 5 ↔ x.val < 5) :
    ValidMate (fun x => σ (mate (σ.symm x))) := by
  have hFsymm : ∀ x y : Fin 14, adjFB (σ.symm x).val (σ.symm y).val = adjFB x.val y.val := by
    intro x y; simpa using (hF (σ.symm x) (σ.symm y)).symm
  have hAsymm : ∀ x : Fin 14, (σ.symm x).val < 5 ↔ x.val < 5 := by
    intro x; simpa using (hA (σ.symm x)).symm
  have hinv' : Function.Involutive (fun x => σ (mate (σ.symm x))) := fun x => by
    dsimp only; rw [Equiv.symm_apply_apply, hm.invol, Equiv.apply_symm_apply]
  have hnf' : ∀ x, σ (mate (σ.symm x)) ≠ x := fun x h => by
    have := congrArg σ.symm h; simp only [Equiv.symm_apply_apply] at this
    exact hm.noFix (σ.symm x) this
  refine ⟨hinv', hnf', ?_, ?_, ?_, ?_⟩
  · intro x
    have := hF (σ.symm x) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at this; rw [this, hm.noF]
  · intro x y hxy
    have h1 : adjFB (σ.symm x).val (σ.symm y).val = true := by rwa [hFsymm]
    have h2 := hm.noDist2 (σ.symm x) (σ.symm y) h1
    have h3 := hF (σ.symm y) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at h3; rw [h3, h2]
  · have hcard : (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (σ (mate (σ.symm x))).val)).card =
        (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (mate x).val)).card := by
      refine Finset.card_bij (fun x _ => σ.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨(hAsymm x).mpr hx.1, ?_⟩
        by_contra hlt
        have hA0 : (mate (σ.symm x)).val < 5 := by omega
        have hA1 := (hA (mate (σ.symm x))).mpr hA0
        omega
      · intro x₁ _ x₂ _ h; exact σ.symm.injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨σ y, ?_, σ.symm_apply_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        refine ⟨(hA y).mpr hy.1, ?_⟩
        by_contra hlt
        have hA0 : (σ (mate y)).val < 5 := by omega
        have hA1 := (hA (mate y)).mp hA0
        omega
    rw [hcard]; exact hm.cross5
  · classical
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hm.noCover
    let fSym : Sym2 (Fin 14) → Sym2 (Fin 14) := Sym2.map σ.symm
    have hadj_iff : ∀ u v : Fin 14,
        (adjFB u.val v.val = true ∨ mate u = v) ↔
        (adjFB (σ u).val (σ v).val = true ∨ σ (mate (σ.symm (σ u))) = σ v) := by
      intro u v; rw [hF u v, Equiv.symm_apply_apply]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (congrArg σ h)
      · rintro (h | h); exact Or.inl h; exact Or.inr (σ.injective h)
    have hmem_edge : ∀ e : Sym2 (Fin 14),
        fSym e ∈ (mkGraphRaw mate hm.invol hm.noFix).edgeFinset ↔
          e ∈ (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change (adjFB (σ.symm u).val (σ.symm v).val = true ∨ mate (σ.symm u) = σ.symm v) ↔
          (adjFB u.val v.val = true ∨ σ (mate (σ.symm u)) = v)
        have := hadj_iff (σ.symm u) (σ.symm v); simpa using this
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 14))) (v : Fin 14),
        ((U.image fSym).filter (v ∈ ·)).card = (U.filter (σ v ∈ ·)).card := by
      intro U v
      refine Finset.card_bij (fun e _ => Sym2.map σ e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_image] at he ⊢
        rcases he with ⟨⟨e', he', rfl⟩, hv⟩
        have hcomp : Sym2.map σ (fSym e') = e' := by
          induction e' using Sym2.ind with | _ u w => simp [fSym]
        rw [hcomp]; refine ⟨he', ?_⟩
        induction e' using Sym2.ind with
        | _ u w =>
          simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective σ.injective h
      · intro e he
        simp only [Finset.mem_filter] at he
        refine ⟨fSym e, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image]
          refine ⟨⟨e, he.1, rfl⟩, ?_⟩
          induction e using Sym2.ind with
          | _ u w =>
            simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he ⊢
            rcases he.2 with h | h
            · exact Or.inl (by rw [← h]; simp)
            · exact Or.inr (by rw [← h]; simp)
        · induction e using Sym2.ind with | _ u w => simp [fSym]
    refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
    · ext e; simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
        · exact (hmem_edge e').mpr (hS he')
        · exact (hmem_edge e').mpr (hT he')
      · intro he
        let e' := Sym2.map σ e
        have hfe' : fSym e' = e := by induction e using Sym2.ind with | _ u w => simp [e', fSym]
        have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he; exact (hmem_edge e').mp he
        rcases Finset.mem_union.mp he'G with h1 | h2
        · exact Or.inl ⟨e', h1, hfe'⟩
        · exact Or.inr ⟨e', h2, hfe'⟩
    · intro v; rw [hcard_filt S v]; exact hSe (σ v)
    · intro v; rw [hcard_filt T v]; exact hTe (σ v)

def conjIso {mate : Fin 14 → Fin 14} (hm : ValidMate mate)
    (σ : Fin 14 ≃ Fin 14)
    (hF : ∀ x y : Fin 14, adjFB (σ x).val (σ y).val = adjFB x.val y.val)
    (hm' : ValidMate (fun x => σ (mate (σ.symm x)))) :
    mkGraphRaw (fun x => σ (mate (σ.symm x))) hm'.invol hm'.noFix ≃g
      mkGraphRaw mate hm.invol hm.noFix where
  toEquiv := σ.symm
  map_rel_iff' := by
    intro u v
    change (adjFB (σ.symm u).val (σ.symm v).val = true ∨ mate (σ.symm u) = σ.symm v) ↔
      (adjFB u.val v.val = true ∨ σ (mate (σ.symm u)) = v)
    have hFs : adjFB (σ.symm u).val (σ.symm v).val = adjFB u.val v.val := by
      simpa using (hF (σ.symm u) (σ.symm v)).symm
    rw [hFs]
    constructor
    · rintro (h | h); exact Or.inl h; exact Or.inr (by rw [h, Equiv.apply_symm_apply])
    · rintro (h | h); exact Or.inl h; exact Or.inr (by rw [← h, Equiv.symm_apply_apply])

lemma exists_adj_of_card_ge5 (P : Fin 5 → Bool)
    (h : 5 ≤ (Finset.univ.filter (fun x : Fin 5 => P x = true)).card) :
    ∃ x : Fin 5, P x = true ∧ P ⟨(x.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ = true := by
  by_contra hall
  push Not at hall
  let c : Fin 5 → Nat := fun x => if P x = true then 1 else 0
  have hsum : (Finset.univ.filter (fun x : Fin 5 => P x = true)).card =
      c 0 + c 1 + c 2 + c 3 + c 4 := by
    rw [Finset.card_filter]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change c 0 + (c 1 + (c 2 + (c 3 + c 4))) = _
    omega
  have hpair : ∀ x : Fin 5, c x + c ⟨(x.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ ≤ 1 := by
    intro x
    have hx := hall x
    dsimp only [c]
    split_ifs with h1 h2
    · exact absurd h2 (hx h1)
    · omega
    · omega
    · omega
  have p0 := hpair 0
  have p1 := hpair 1
  have p2 := hpair 2
  have p3 := hpair 3
  have p4 := hpair 4
  change c 0 + c 1 ≤ 1 at p0
  change c 1 + c 2 ≤ 1 at p1
  change c 2 + c 3 ≤ 1 at p2
  change c 3 + c 4 ≤ 1 at p3
  change c 4 + c 0 ≤ 1 at p4
  omega

lemma validMate_shortCover {mate : Fin 14 → Fin 14} (hm : ValidMate mate) :
    HasShortCover (mkGraphRaw mate hm.invol hm.noFix) := by
  let P : Fin 5 → Bool := fun x => decide (5 ≤ (mate ⟨x.val, by omega⟩).val)
  have hP5 : 5 ≤ (Finset.univ.filter (fun x : Fin 5 => P x = true)).card := by
    have hcard : (Finset.univ.filter (fun x : Fin 5 => P x = true)).card =
        (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (mate x).val)).card := by
      refine Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin 14)) ?_ ?_ ?_
      · intro x hx
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx ⊢
        exact ⟨x.isLt, hx⟩
      · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun z : Fin 14 => z.val) h)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨y.val, hy.1⟩, ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact hy.2
    rw [hcard]; exact hm.cross5
  obtain ⟨x0, hx0_1, hx0_2⟩ := exists_adj_of_card_ge5 P hP5
  simp only [P, decide_eq_true_eq] at hx0_1 hx0_2
  let x0_N : Fin 14 := ⟨x0.val, by omega⟩
  let x1_N : Fin 14 := ⟨(x0.val + 1) % 5, by omega⟩
  have hx0_ge : 5 ≤ (mate x0_N).val := hx0_1
  have hx1_ge : 5 ≤ (mate x1_N).val := hx0_2
  let r : Fin 5 := ⟨(5 - x0.val) % 5, Nat.mod_lt _ (by omega)⟩
  let s : Fin 9 := ⟨(9 - ((mate x0_N).val - 5)) % 9, Nat.mod_lt _ (by omega)⟩
  let σA : Fin 14 ≃ Fin 14 := Equiv.ofBijective (rotA r) (Finite.injective_iff_bijective.mp (rotA_props r).1)
  let σB : Fin 14 ≃ Fin 14 := Equiv.ofBijective (rotB s) (Finite.injective_iff_bijective.mp (rotB_props s).1)
  let mA := fun x => σA (mate (σA.symm x))
  have hmA : ValidMate mA := validMate_conj hm σA (rotA_props r).2.1 (rotA_props r).2.2
  let m1 := fun x => σB (mA (σB.symm x))
  have hm1 : ValidMate m1 := validMate_conj hmA σB (rotB_props s).2.1 (rotB_props s).2.2
  have hm1_0 : m1 0 = 5 := by
    have hσA_x0 : σA x0_N = 0 := by
      apply Fin.ext; change (rotA r x0_N).val = 0
      unfold rotA; rw [dif_pos (show x0_N.val < 5 from x0.isLt)]
      dsimp only [r, x0_N]; omega
    have hσB_0 : σB 0 = 0 := by
      apply Fin.ext; change (rotB s 0).val = 0; unfold rotB; simp
    have hσA_mx0 : σA (mate x0_N) = mate x0_N := by
      apply Fin.ext; change (rotA r (mate x0_N)).val = (mate x0_N).val
      unfold rotA; rw [dif_neg (by omega)]
    have hσB_mx0 : σB (mate x0_N) = 5 := by
      apply Fin.ext; change (rotB s (mate x0_N)).val = 5
      unfold rotB; rw [dif_neg (by omega)]
      dsimp only [s]; omega
    have h1 : σB.symm 0 = 0 := σB.symm_apply_eq.mpr hσB_0.symm
    have h2 : σA.symm 0 = x0_N := σA.symm_apply_eq.mpr hσA_x0.symm
    dsimp only [m1, mA]
    rw [h1, h2, hσA_mx0, hσB_mx0]
  have hm1_1_ge : 5 ≤ (m1 1).val := by
    have hσA_x1 : σA x1_N = 1 := by
      apply Fin.ext; change (rotA r x1_N).val = 1
      unfold rotA; rw [dif_pos (by dsimp only [x1_N]; omega)]
      dsimp only [r, x1_N]; omega
    have hσB_1 : σB 1 = 1 := by
      apply Fin.ext; change (rotB s 1).val = 1; unfold rotB; simp
    have hσA_mx1 : σA (mate x1_N) = mate x1_N := by
      apply Fin.ext; change (rotA r (mate x1_N)).val = (mate x1_N).val
      unfold rotA; rw [dif_neg (by omega)]
    have h1 : σB.symm 1 = 1 := σB.symm_apply_eq.mpr hσB_1.symm
    have h2 : σA.symm 1 = x1_N := σA.symm_apply_eq.mpr hσA_x1.symm
    dsimp only [m1, mA]
    rw [h1, h2, hσA_mx1]
    change 5 ≤ (rotB s (mate x1_N)).val
    unfold rotB; rw [dif_neg (by omega)]
    dsimp only; omega
  let σfB : Fin 14 ≃ Fin 14 := Equiv.ofBijective flipB (Finite.injective_iff_bijective.mp flipB_props.1)
  let m2 := fun x => σfB (m1 (σfB.symm x))
  have hm2 : ValidMate m2 := validMate_conj hm1 σfB flipB_props.2.1 flipB_props.2.2
  have hcover_of_norm : ∀ (mn : Fin 14 → Fin 14) (hmn : ValidMate mn),
      mn 0 = 5 → 5 ≤ (mn 1).val → (mn 1).val ≤ 9 →
      HasShortCover (mkGraphRaw mn hmn.invol hmn.noFix) := by
    intro mn hmn hmn0 hge hle
    have hneA : (mn 1).val ≠ 5 := by
      intro hA0
      have h1A : mn 1 = 5 := Fin.ext hA0
      have h01 : (0 : Fin 14) = 1 := hmn.invol.injective (by rw [hmn0, h1A])
      exact (by decide : (0 : Fin 14) ≠ 1) h01
    have hneA1 : (mn 1).val ≠ 6 := by
      intro hA1
      have h0' : (⟨(0 : Fin 5).val, by omega⟩ : Fin 14) = 0 := rfl
      have h1' : (⟨nextF (0 : Fin 5).val, nextF_ltN (by omega)⟩ : Fin 14) = 1 := rfl
      exact cross4_contradiction hmn 0
        (by rw [h0', hmn0]; decide)
        (by rw [h1']; omega)
        (Or.inr (by rw [h0', h1', hmn0, hA1]; decide))
    have hag1 := agrees_setPair hmn (agrees_m0 hmn hmn0) 1
    have hcases : (mn 1).val = 7 ∨ (mn 1).val = 8 ∨ (mn 1).val = 9 := by omega
    rcases hcases with hv7 | hv8 | hv9
    · rw [hv7] at hag1
      exact checkCert_sound hmn cert7 (setPair m0 1 7) hag1 cert_valid_7
    · rw [hv8] at hag1
      exact checkCert_sound hmn cert8 (setPair m0 1 8) hag1 cert_valid_8
    · rw [hv9] at hag1
      exact checkCert_sound hmn cert9 (setPair m0 1 9) hag1 cert_valid_9
  have hm1_cover : HasShortCover (mkGraphRaw m1 hm1.invol hm1.noFix) := by
    by_cases hle : (m1 1).val ≤ 9
    · exact hcover_of_norm m1 hm1 hm1_0 hm1_1_ge hle
    · have hm2_0 : m2 0 = 5 := by
        have h0 : σfB 0 = 0 := by decide
        have hA0 : σfB 5 = 5 := by decide
        have h0s : σfB.symm 0 = 0 := σfB.symm_apply_eq.mpr h0.symm
        dsimp only [m2]; rw [h0s, hm1_0, hA0]
      have hm2_range : 5 ≤ (m2 1).val ∧ (m2 1).val ≤ 9 := by
        have h1 : σfB 1 = 1 := by decide
        have h1s : σfB.symm 1 = 1 := σfB.symm_apply_eq.mpr h1.symm
        dsimp only [m2]; rw [h1s]
        change 5 ≤ (flipB (m1 1)).val ∧ (flipB (m1 1)).val ≤ 9
        unfold flipB; rw [dif_neg (by omega)]
        dsimp only
        have hN := (m1 1).isLt
        omega
      exact hasShortCover_of_iso (conjIso hm1 σfB flipB_props.2.1 hm2)
        (hcover_of_norm m2 hm2 hm2_0 hm2_range.1 hm2_range.2)
  exact hasShortCover_of_iso (conjIso hm σA (rotA_props r).2.1 hmA)
    (hasShortCover_of_iso (conjIso hmA σB (rotB_props s).2.1 hm1) hm1_cover)

/- ### 6. Abstract `[5, 9]` 2-factor transfer to `Fin 14` -/

lemma cycle_getVert_inj {V : Type*} {F : SimpleGraph V} {u0 : V} {c : F.Walk u0 u0}
    (hc : c.IsCycle) {i j : Nat} (hi : i < c.length) (hj : j < c.length)
    (heq : c.getVert i = c.getVert j) : i = j := by
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_supp : c.support.length = c.length + 1 := c.length_support
  have htail_get : ∀ k (hk0 : 0 < k) (hk : k ≤ c.length),
      c.support.tail[k - 1]'(by simp [hlen_supp]; omega) = c.getVert k := by
    intro k hk0 hk
    rw [List.getElem_tail]
    have hidx : k - 1 + 1 = k := by omega
    have hs := (c.getVert_eq_support_getElem hk).symm
    convert hs using 2
  by_cases hi0 : i = 0
  · subst hi0
    by_contra hj0
    have hlast : c.getVert c.length = c.getVert 0 := by
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    have h1 := htail_get j (by omega) (by omega)
    have h2 := (htail_get c.length (by have := hc.three_le_length; omega) le_rfl).trans hlast
    have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨j - 1, by simp [hlen_supp]; omega⟩)
      (a₂ := ⟨c.length - 1, by simp [hlen_supp]; omega⟩)
      (by simp only [h1, h2, heq])
    have := congrArg Fin.val hidx; dsimp only at this; omega
  · by_cases hj0 : j = 0
    · subst hj0
      have hlast : c.getVert c.length = c.getVert 0 := by
        rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      have h1 := htail_get i (by omega) (by omega)
      have h2 := (htail_get c.length (by have := hc.three_le_length; omega) le_rfl).trans hlast
      have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i - 1, by simp [hlen_supp]; omega⟩)
        (a₂ := ⟨c.length - 1, by simp [hlen_supp]; omega⟩)
        (by simp only [h1, h2, heq])
      have := congrArg Fin.val hidx; dsimp only at this; omega
    · have h1 := htail_get i (by omega) (by omega)
      have h2 := htail_get j (by omega) (by omega)
      have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i - 1, by simp [hlen_supp]; omega⟩)
        (a₂ := ⟨j - 1, by simp [hlen_supp]; omega⟩)
        (by simp only [h1, h2, heq])
      have := congrArg Fin.val hidx; dsimp only at this; omega

lemma mem_cycle_verts_iff {V : Type*} {F : SimpleGraph V} {u0 : V} {c : F.Walk u0 u0}
    (hc : c.IsCycle) (v : V) :
    v ∈ c.toSubgraph.verts ↔ ∃ i < c.length, c.getVert i = v := by
  rw [SimpleGraph.Walk.mem_verts_toSubgraph]
  constructor
  · intro hv
    rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hv
    rcases hv with ⟨i, rfl, hi⟩
    by_cases hilt : i < c.length
    · exact ⟨i, hilt, rfl⟩
    · have hieq : i = c.length := by omega
      subst hieq
      refine ⟨0, Nat.lt_of_lt_of_le (by omega : 0 < 3) hc.three_le_length, ?_⟩
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  · rintro ⟨i, _, rfl⟩
    exact SimpleGraph.Walk.getVert_mem_support c i

lemma cycle_adj_succ {V : Type*} {F : SimpleGraph V} {u0 : V} {c : F.Walk u0 u0}
    {i : Nat} (hi : i < c.length) :
    F.Adj (c.getVert i) (c.getVert ((i + 1) % c.length)) := by
  have hadj := c.adj_getVert_succ hi
  by_cases hlast : i + 1 < c.length
  · rwa [Nat.mod_eq_of_lt hlast]
  · have heq : i + 1 = c.length := by omega
    rw [heq, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
    rwa [heq, SimpleGraph.Walk.getVert_length] at hadj

lemma even_card_of_invol_filter {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (m : V → V) (hi : Function.Involutive m) (hnf : ∀ x, m x ≠ x)
    (hclosed : ∀ x ∈ S, m x ∈ S) : Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hemp : S = ∅
    · rw [hemp, Finset.card_empty] at hcard; rw [← hcard]; exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hmx : m x ∈ S := hclosed x hx
      let S' := (S.erase x).erase (m x)
      have hS'_card : S'.card + 2 = S.card := by
        have h1 : m x ∈ S.erase x := Finset.mem_erase.mpr ⟨hnf x, hmx⟩
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one h1
        have h3 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hS'_closed : ∀ y ∈ S', m y ∈ S' := by
        intro y hy
        simp only [S', Finset.mem_erase] at hy ⊢
        refine ⟨?_, ?_, hclosed y hy.2.2⟩
        · intro h; exact hy.2.1 (by rw [← hi y, h, hi x])
        · intro h; exact hy.1 (by rw [← hi y, h])
      have hev := ih S'.card (by omega) S' hS'_closed rfl
      rcases hev with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

theorem main_proof :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  intro V _ _ G F _ mate rs hCy hd hu hF hm hn hsep ha htri _ hcut hNp hl
  cases rs with
  | nil => simp at hl
  | cons p1 rest1 =>
    cases rest1 with
    | nil => simp at hl
    | cons p2 rest2 =>
      cases rest2 with
      | cons _ _ => simp at hl
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
        rcases p1 with ⟨a1, c1⟩
        rcases p2 with ⟨a2, c2⟩
        have hc1 : c1.IsCycle := hCy ⟨a1, c1⟩ (by simp)
        have hc2 : c2.IsCycle := hCy ⟨a2, c2⟩ (by simp)
        have hl1 : c1.length = 5 := hl.1
        have hl2 : c2.length = 9 := hl.2
        have hdisj : Disjoint c1.toSubgraph.verts c2.toSubgraph.verts := by
          simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hd
          exact hd.1
        have hcover : ∀ v : V, v ∈ c1.toSubgraph.verts ∨ v ∈ c2.toSubgraph.verts := by
          intro v
          obtain ⟨p, hp, hv⟩ := hu v
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact Or.inl hv
          · exact Or.inr hv
        let eFun : Fin 14 → V := fun x =>
          if x.val < 5 then c1.getVert x.val else c2.getVert (x.val - 5)
        have heFun_mem1 : ∀ x : Fin 14, x.val < 5 → eFun x ∈ c1.toSubgraph.verts := by
          intro x hx
          dsimp only [eFun]; rw [if_pos hx]
          exact (mem_cycle_verts_iff hc1 _).mpr ⟨x.val, by omega, rfl⟩
        have heFun_mem2 : ∀ x : Fin 14, ¬ (x.val < 5) → eFun x ∈ c2.toSubgraph.verts := by
          intro x hx
          dsimp only [eFun]; rw [if_neg hx]
          exact (mem_cycle_verts_iff hc2 _).mpr ⟨x.val - 5, by omega, rfl⟩
        have heInj : Function.Injective eFun := by
          intro x y hxy
          by_cases hx : x.val < 5 <;> by_cases hy : y.val < 5
          · dsimp only [eFun] at hxy; rw [if_pos hx, if_pos hy] at hxy
            exact Fin.ext (cycle_getVert_inj hc1 (by omega) (by omega) hxy)
          · exfalso
            have h1 := heFun_mem1 x hx; have h2 := heFun_mem2 y hy
            rw [hxy] at h1; exact Set.disjoint_left.mp hdisj h1 h2
          · exfalso
            have h1 := heFun_mem1 y hy; have h2 := heFun_mem2 x hx
            rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj h1 h2
          · dsimp only [eFun] at hxy; rw [if_neg hx, if_neg hy] at hxy
            have hsub := cycle_getVert_inj hc2 (by omega) (by omega) hxy
            exact Fin.ext (by omega)
        have heSurj : Function.Surjective eFun := by
          intro v
          rcases hcover v with hv1 | hv2
          · obtain ⟨i, hi, rfl⟩ := (mem_cycle_verts_iff hc1 v).mp hv1
            refine ⟨⟨i, by omega⟩, ?_⟩
            dsimp only [eFun]; rw [if_pos (by omega)]
          · obtain ⟨j, hj, rfl⟩ := (mem_cycle_verts_iff hc2 v).mp hv2
            refine ⟨⟨5 + j, by omega⟩, ?_⟩
            dsimp only [eFun]; rw [if_neg (by omega)]; simp
        let e : Fin 14 ≃ V := Equiv.ofBijective eFun ⟨heInj, heSurj⟩
        have hF_fwd : ∀ x : Fin 14, F.Adj (e x) (e ⟨nextF x.val, nextF_ltN x.isLt⟩) := by
          intro x
          change F.Adj (eFun x) (eFun ⟨nextF x.val, nextF_ltN x.isLt⟩)
          by_cases hx : x.val < 5
          · have hnx : nextF x.val < 5 := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
            dsimp only [eFun]; rw [if_pos hx, if_pos hnx]
            have hmod : nextF x.val = (x.val + 1) % c1.length := by
              rw [hl1]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
            rw [hmod]; exact cycle_adj_succ (by omega)
          · have hnx : ¬ (nextF x.val < 5) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
            dsimp only [eFun]; rw [if_neg hx, if_neg hnx]
            have hmod : nextF x.val - 5 = ((x.val - 5) + 1) % c2.length := by
              rw [hl2]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
            rw [hmod]; exact cycle_adj_succ (by omega)
        have hF_bwd : ∀ x : Fin 14, F.Adj (e x) (e ⟨prevF x.val, prevF_ltN x.isLt⟩) := by
          intro x
          have hpn : nextF (prevF x.val) = x.val := nextF_prevF x
          have h := hF_fwd ⟨prevF x.val, prevF_ltN x.isLt⟩
          have heq : (⟨nextF (prevF x.val), nextF_ltN (prevF_ltN x.isLt)⟩ : Fin 14) = x := Fin.ext hpn
          rw [heq] at h; exact h.symm
        have hF_iff : ∀ x y : Fin 14, F.Adj (e x) (e y) ↔ adjFB x.val y.val = true := by
          intro x y
          let p : Fin 14 := ⟨prevF x.val, prevF_ltN x.isLt⟩
          let q : Fin 14 := ⟨nextF x.val, nextF_ltN x.isLt⟩
          have hpq : e p ≠ e q := fun h => prevF_ne_nextF x (congrArg Fin.val (e.injective h))
          have hpair_sub : ({e p, e q} : Set V) ⊆ F.neighborSet (e x) := by
            intro w hw
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with rfl | rfl
            · exact hF_bwd x
            · exact hF_fwd x
          have hpair_ncard : ({e p, e q} : Set V).ncard = 2 := Set.ncard_pair hpq
          have hnbr_eq : ({e p, e q} : Set V) = F.neighborSet (e x) :=
            Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hpair_ncard, hF (e x)]) (Set.toFinite _)
          constructor
          · intro hadj
            have hmem : e y ∈ ({e p, e q} : Set V) := hnbr_eq.symm ▸ hadj
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with h1 | h2
            · have hy : y = p := e.injective h1; rw [hy]; exact prevF_adjFB x
            · have hy : y = q := e.injective h2; rw [hy]; exact nextF_adjFB x
          · intro hadj
            unfold adjFB at hadj
            simp only [Bool.or_eq_true, beq_iff_eq] at hadj
            rcases hadj with h1 | h2
            · have hy : y = p := Fin.ext h1; rw [hy]; exact hF_bwd x
            · have hy : y = q := Fin.ext h2; rw [hy]; exact hF_fwd x
        let m : Fin 14 → Fin 14 := fun x => e.symm (mate (e x))
        have hm_invol : Function.Involutive m := fun x => by
          dsimp only [m]; rw [Equiv.apply_symm_apply, hm, Equiv.symm_apply_apply]
        have hm_noFix : ∀ x, m x ≠ x := fun x h => by
          have := congrArg e h; simp only [m, Equiv.apply_symm_apply] at this; exact hn (e x) this
        have hm_noF : ∀ x, adjFB x.val (m x).val = false := by
          intro x; by_contra h
          have ht : adjFB x.val (m x).val = true := Bool.eq_true_of_not_eq_false h
          have hf := (hF_iff x (m x)).mpr ht
          simp only [m, Equiv.apply_symm_apply] at hf; exact hsep (e x) hf
        have hm_noDist2 : ∀ x y : Fin 14, adjFB x.val y.val = true → adjFB y.val (m x).val = false := by
          intro x y hxy; by_contra h
          have hyz : adjFB y.val (m x).val = true := Bool.eq_true_of_not_eq_false h
          have hGxy : G.Adj (e x) (e y) := (ha _ _).mpr (Or.inl ((hF_iff x y).mpr hxy))
          have hGyz : G.Adj (e y) (e (m x)) := (ha _ _).mpr (Or.inl ((hF_iff y (m x)).mpr hyz))
          have hGxz : G.Adj (e x) (e (m x)) := (ha _ _).mpr (Or.inr (by simp [m]))
          have hne_xy : e x ≠ e y := hGxy.ne
          have hne_yz : e y ≠ e (m x) := hGyz.ne
          have hne_xz : e x ≠ e (m x) := hGxz.ne
          apply htri ({e x, e y, e (m x)} : Finset V)
          refine ⟨?_, ?_⟩
          · intro u hu v hv huv
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact absurd rfl huv
            · exact hGxy
            · exact hGxz
            · exact hGxy.symm
            · exact absurd rfl huv
            · exact hGyz
            · exact hGxz.symm
            · exact hGyz.symm
            · exact absurd rfl huv
          · rw [Finset.card_insert_of_notMem (by simp [hne_xy, hne_xz]), Finset.card_pair hne_yz]
        have hm_cross5 : 5 ≤ (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (m x).val)).card := by
          let L : Set V := c1.toSubgraph.verts
          have hFtoG : F ≤ G := fun u v h => (ha u v).mpr (Or.inl h)
          have hPL : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
            refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
            intro v hv
            rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
              SimpleGraph.Walk.support_map] at hv
            rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
            exact (SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw
          have hPLc : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
            refine ⟨a2, c2.mapLe hFtoG, hc2.mapLe hFtoG, ?_⟩
            intro v hv
            rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
              SimpleGraph.Walk.support_map] at hv
            rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
            exact Set.disjoint_right.mp hdisj ((SimpleGraph.Walk.mem_verts_toSubgraph c2).mpr hw)
          have hcut4 := hcut L hPL hPLc
          let crossSet : Finset (Fin 14) := Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (m x).val)
          have hcut_eq : ({e0 : Sym2 V | ∃ u v, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) =
              ((crossSet.image (fun x => s(e x, e (m x))) : Finset (Sym2 V)) : Set (Sym2 V)) := by
            ext e0
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, crossSet,
              Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨u, v, rfl, haL, hbL, hab⟩
              let x := e.symm u
              let y := e.symm v
              have hxA : x.val < 5 := by
                by_contra h
                have h2 := heFun_mem2 x h; have h1 : eFun x = u := e.apply_symm_apply u
                rw [h1] at h2; exact Set.disjoint_left.mp hdisj haL h2
              have hyA : 5 ≤ y.val := by
                by_contra h
                have h1 := heFun_mem1 y (by omega); have h2 : eFun y = v := e.apply_symm_apply v
                rw [h2] at h1; exact hbL h1
              have hnotF : ¬ F.Adj u v := by
                intro hf
                have hfb : adjFB x.val y.val = true := by
                  have := (hF_iff x y).mp; simp only [x, y, Equiv.apply_symm_apply] at this; exact this hf
                have hno : ∀ u0 v0 : Fin 14, u0.val < 5 → 5 ≤ v0.val → adjFB u0.val v0.val = false := by decide
                rw [hno x y hxA hyA] at hfb; cases hfb
              have hmate : mate u = v := by
                rcases (ha u v).mp hab with hf | hmt
                · exact absurd hf hnotF
                · exact hmt
              have hmx : m x = y := by dsimp only [m, x, y]; rw [Equiv.apply_symm_apply, hmate]
              refine ⟨x, ⟨hxA, by rw [hmx]; exact hyA⟩, ?_⟩
              simp [x, y, hmx]
            · rintro ⟨x, ⟨hxA, hmxA⟩, rfl⟩
              refine ⟨e x, e (m x), rfl, heFun_mem1 x hxA, ?_, (ha _ _).mpr (Or.inr (by simp [m]))⟩
              intro hmem; exact Set.disjoint_left.mp hdisj hmem (heFun_mem2 (m x) (by omega))
          have h4le : 4 ≤ crossSet.card := by
            dsimp only at hcut4
            rw [hcut_eq, Set.ncard_coe_finset] at hcut4
            exact le_trans hcut4 Finset.card_image_le
          let AA := Finset.univ.filter (fun x : Fin 14 => x.val < 5)
          let intA := Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ (m x).val < 5)
          have hAA_card : AA.card = 5 := by decide
          have hpart : intA.card + crossSet.card = AA.card := by
            have hdisjA : Disjoint intA crossSet :=
              Finset.disjoint_left.mpr fun x h1 h2 => by
                simp only [intA, crossSet, Finset.mem_filter] at h1 h2; omega
            have hunion : intA ∪ crossSet = AA := by
              ext x
              simp only [intA, crossSet, AA, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            rw [← Finset.card_union_of_disjoint hdisjA, hunion]
          have hint_even : Even intA.card := by
            refine even_card_of_invol_filter intA m hm_invol hm_noFix ?_
            intro x hx
            simp only [intA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨hx.2, by rw [hm_invol x]; exact hx.1⟩
          rcases hint_even with ⟨r, hr⟩
          change 5 ≤ crossSet.card
          omega
        have hm_noCover : ¬ ∃ S T : Finset (Sym2 (Fin 14)),
            let GN := mkGraphRaw m hm_invol hm_noFix
            S ⊆ GN.edgeFinset ∧ T ⊆ GN.edgeFinset ∧ S ∪ T = GN.edgeFinset ∧
              (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
          rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
          apply hNp
          let fSym : Sym2 (Fin 14) → Sym2 V := Sym2.map e
          have hmem_edge : ∀ e0 : Sym2 (Fin 14),
              fSym e0 ∈ G.edgeFinset ↔
                e0 ∈ (mkGraphRaw m hm_invol hm_noFix).edgeFinset := by
            intro e0
            induction e0 using Sym2.ind with
            | _ u v =>
              simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
              change G.Adj (e u) (e v) ↔ (adjFB u.val v.val = true ∨ m u = v)
              rw [ha (e u) (e v), hF_iff u v]
              constructor
              · rintro (h | h); exact Or.inl h; exact Or.inr (by dsimp only [m]; rw [h, Equiv.symm_apply_apply])
              · rintro (h | h); exact Or.inl h; exact Or.inr (by have := congrArg e h; simpa [m] using this)
          have hcard_filt : ∀ (U : Finset (Sym2 (Fin 14))) (v : V),
              ((U.image fSym).filter (v ∈ ·)).card = (U.filter (e.symm v ∈ ·)).card := by
            intro U v
            refine Finset.card_bij (fun e0 _ => Sym2.map e.symm e0) ?_ ?_ ?_
            · intro e0 he0
              simp only [Finset.mem_filter, Finset.mem_image] at he0 ⊢
              rcases he0 with ⟨⟨e', he', rfl⟩, hv⟩
              have hcomp : Sym2.map e.symm (fSym e') = e' := by
                induction e' using Sym2.ind with | _ u w => simp [fSym]
              rw [hcomp]; refine ⟨he', ?_⟩
              induction e' using Sym2.ind with
              | _ u w =>
                simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
                rcases hv with rfl | rfl
                · exact Or.inl (by simp)
                · exact Or.inr (by simp)
            · intro e₁ _ e₂ _ h; exact Sym2.map.injective e.symm.injective h
            · intro e0 he0
              simp only [Finset.mem_filter] at he0
              refine ⟨fSym e0, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_image]
                refine ⟨⟨e0, he0.1, rfl⟩, ?_⟩
                induction e0 using Sym2.ind with
                | _ u w =>
                  simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he0 ⊢
                  rcases he0.2 with h | h
                  · exact Or.inl (by rw [← h]; simp)
                  · exact Or.inr (by rw [← h]; simp)
              · induction e0 using Sym2.ind with | _ u w => simp [fSym]
          refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
          · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
          · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
          · ext e0; simp only [Finset.mem_union, Finset.mem_image]
            constructor
            · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
              · exact (hmem_edge e').mpr (hS he')
              · exact (hmem_edge e').mpr (hT he')
            · intro he0
              let e' := Sym2.map e.symm e0
              have hfe' : fSym e' = e0 := by induction e0 using Sym2.ind with | _ u w => simp [e', fSym]
              have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he0; exact (hmem_edge e').mp he0
              rcases Finset.mem_union.mp he'G with h1 | h2
              · exact Or.inl ⟨e', h1, hfe'⟩
              · exact Or.inr ⟨e', h2, hfe'⟩
          · intro v; rw [hcard_filt S v]; exact hSe (e.symm v)
          · intro v; rw [hcard_filt T v]; exact hTe (e.symm v)
        let isoG : mkGraphRaw m hm_invol hm_noFix ≃g G :=
          { toEquiv := e
            map_rel_iff' := by
              intro u v
              change G.Adj (e u) (e v) ↔ (adjFB u.val v.val = true ∨ m u = v)
              rw [ha (e u) (e v), hF_iff u v]
              constructor
              · rintro (h | h); exact Or.inl h; exact Or.inr (by dsimp only [m]; rw [h, Equiv.symm_apply_apply])
              · rintro (h | h); exact Or.inl h; exact Or.inr (by have := congrArg e h; simpa [m] using this) }
        exact hasShortCover_of_iso isoG
          (validMate_shortCover ⟨hm_invol, hm_noFix, hm_noF, hm_noDist2, hm_cross5, hm_noCover⟩)

end Snark59

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 :=
  Snark59.main_proof
