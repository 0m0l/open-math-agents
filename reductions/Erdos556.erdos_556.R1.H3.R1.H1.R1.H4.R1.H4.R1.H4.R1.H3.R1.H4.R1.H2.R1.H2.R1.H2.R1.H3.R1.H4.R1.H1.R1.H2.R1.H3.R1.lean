import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1`

Clean 2-level per-stage split of residual cherry box `(11, 1, 6)` (`H1` = stage 0,
`H2` = stage 1, `H3` = stages 2 & 3 split in `H3.R1`, `H4` = 3-conn cherry ascent & Voss closure).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1

open SimpleGraph Finset
open scoped Classical

private def phi1 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.image u).max.getD 0)

private def phi2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)

private noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

private def Top2CoreEngine : Prop :=
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min → 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi2 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 4 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        (∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
        phi2 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (u : Fin a ⊕ Fin b → ℕ) (K E : Finset (Fin a ⊕ Fin b)),
        E ⊆ K → 3 ≤ (K \ E).card → (∀ v ∈ K, u_min ≤ u v) →
        (∀ v ∈ K, (E.filter (G.Adj v)).card ≤ 1) →
        phi2 K u < D * bipEdgesIn G K →
        phi2 (K \ E) (fun v => u v - D) < D * bipEdgesIn G (K \ E))

private def BipGHLM : Prop :=
  ∀ (a b : ℕ), 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (x y : Fin a ⊕ Fin b), x ≠ y → ¬ G.Adj x y →
        let Gxy : SimpleGraph (Fin a ⊕ Fin b) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
        (Gxy.Connected ∧ ∀ v : Fin a ⊕ Fin b, (Gxy.induce {w | w ≠ v}).Connected) →
        ∀ k : ℕ, 1 ≤ k →
          (∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
            k + 1 ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

private def JacksonVZ : Prop :=
  (∀ (m a b : ℕ), 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))) ∧
  (∀ (m a b : ℕ), 5 ≤ m → m ≤ a → m ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (Finset.univ.filter fun y : Fin b => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ G)

/- ### Auxiliary Computable Functions for `H1` and `H2` -/

private def dCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    if L % 4 = 0 then L / 2
    else if L % 2 = 1 then (L - 1) / 2
    else (L - 2) / 2
  else if m - 3 ≤ d then 2
  else (2 * L) / (d + 3)

private def eCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 ≤ d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))

private def alphaIv (u d : ℕ) : ℕ :=
  2 * (u / (d + 3)) + min 2 (u % (d + 3))

private def maxPairSumFloor (i j cap S_tot : ℕ) : ℕ :=
  if i = j then
    if i = 0 then 2 * cap else 2 * min cap (S_tot / i)
  else
    let lo := min i j
    let hi := max i j
    let v1 := min (2 * cap) ((2 * S_tot) / hi)
    let x2 := min cap (S_tot / lo)
    let y2 := min x2 ((S_tot - lo * x2) / (hi - lo))
    max v1 (x2 + y2)

private def bestPathMaxPairFloor (i1 i2 : ℕ) (rem : List ℕ) (cap S_tot : ℕ) : ℕ :=
  let hi_e := max i1 i2
  let lo_e := min i1 i2
  let zipA : List ℕ → Bool → List ℕ := fun l startLeft =>
    ((List.range l.length).foldl (fun (st : List ℕ × List ℕ × Bool) _ =>
      match st.1 with
      | [] => st
      | x :: xs =>
        if st.2.2 then (xs, x :: st.2.1, false)
        else
          match (x :: xs).reverse with
          | [] => st
          | y :: ys => (ys.reverse, y :: st.2.1, true)) (l, [], startLeft)).2.1.reverse
  let seqA := hi_e :: (zipA rem true ++ [lo_e])
  let seqB := hi_e :: (zipA rem false ++ [lo_e])
  let evalSeq : List ℕ → ℕ := fun s =>
    (s.zip s.tail).foldl (fun acc p => max acc (maxPairSumFloor p.1 p.2 cap S_tot)) 0
  min (evalSeq seqA) (evalSeq seqB)

private def zhCheckOk (a t y0 S_tot r_drop : ℕ) : Bool :=
  let ap := a - r_drop
  if ¬ (2 ≤ t ∧ t ≤ a ∧ 2 * t > a ∧ r_drop + 2 ≤ t ∧ ap + 1 ≤ y0) then false
  else if a = t then true
  else
    let q := a - t
    let cap := y0 - t
    let Aprime := (List.range ap).map (fun j => r_drop + 1 + j)
    let i1s := (List.range (a - t + 1)).map (fun j => t + j)
    let i2s := (List.range (a - (t - 1) + 1)).map (fun j => (t - 1) + j)
    i1s.all fun i1 =>
      i2s.all fun i2 =>
        if i1 = i2 then true
        else
          let avail := Aprime.filter (fun x => decide (x ≠ i1 ∧ x ≠ i2))
          (List.range (ap - 1)).all fun k =>
            let rem := avail.drop (avail.length - k)
            let w := bestPathMaxPairFloor i1 i2 rem cap S_tot
            decide (w + 2 + min (2 * q) (k + 1) ≤ y0)

/- ### Engine Specifications `H1` and `H2` -/

private def missBound (q c d : ℕ) : ℕ :=
  let span := d + 3
  c * (span / q) + min c (span % q)

private def maxDfreeQR (L d q r : ℕ) : ℕ :=
  let h := L / q
  let cap_all := dCSharp (L - d) d
  if r = q then cap_all
  else
    let base0 :=
      if q = 2 then L / 4
      else if q % 2 = 1 then min r ((q - 1) / 2) * h
      else
        let v0 := min r (2 * (q / 4)) * h
        if q / 2 ≤ r then max v0 (L / 4 + min (r - q / 2) (q / 4) * h)
        else v0
    let base1 := if 2 ≤ q ∧ q ≤ d + 1 ∧ 2 ≤ h then min base0 (r * (h / 2)) else base0
    min cap_all base1

private def minRForQ (L d q w : ℕ) : ℕ :=
  if w = 0 then 0
  else
    match (List.range q).find? (fun k => decide (w ≤ maxDfreeQR L d q (k + 1))) with
    | some k => k + 1
    | none => q

private def kappaWin (m d wa wb : ℕ) : ℕ :=
  if wa = 0 ∨ wb = 0 then 0
  else
    let L := m + d
    let divs := (List.range L).filterMap fun k =>
      let q := k + 1
      if L % q = 0 then some q else none
    divs.foldl (fun best q =>
      let h := L / q
      let ra := minRForQ L d q wa
      let rb := minRForQ L d q wb
      let c_min := min q (max ((wa + h - 1) / h) (max ((wb + h - 1) / h) (ra + rb - 1)))
      min best (c_min * h - missBound q c_min d)) (m - 3)

private def TradeoffAndZipperEngines : Prop :=
  -- (1) Cyclic Gap-Partition Sumset Theorem (powering exact Gap-DP tradeoffs on `ZMod L`)
  (∀ (L d k : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d → 1 ≤ k → k < L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ (S ×ˢ T).image (fun p => p.1 - p.2)) →
      ∃ gaps : List ℕ,
        gaps.length = S.card ∧
        gaps.sum = L ∧
        (∀ g ∈ gaps, g = 1 ∨ d + 2 ≤ g) ∧
        (∀ i : Fin gaps.length,
          gaps[i.val] = 1 → gaps[(i.val + 1) % gaps.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ≠ 1) ∧
        T.card ≤ (gaps.map fun g => alphaIv (g - k) d).sum) ∧
  -- (2) Theorem H3-4 Divisor-Kneser Window Cap (`kappaWin m d wa wb`)
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    let L := m + d
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      kappaWin m d S.card T.card ≤
        ((Finset.Icc 1 (m - 3)).filter (fun r => (r : ZMod L) ∈ D)).card) ∧
  -- (3) Unified Zipper-Hall & Dropped-Zipper-Hall Common-Neighbor Path Engine
  (∀ (a y0 t S_tot r_drop : ℕ),
    zhCheckOk a t y0 S_tot r_drop = true →
    ∀ G : SimpleGraph (Fin a ⊕ Fin y0),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin y0, t ≤ (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      a * y0 ≤ (Finset.univ.filter fun p : Fin a × Fin y0 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card + S_tot →
      ∀ (y1 y2 : Fin y0), y1 ≠ y2 →
        ∀ k : ℕ, 1 ≤ k → k ≤ a - r_drop →
          ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k)

/- ### Auxiliary Computable Functions for `H3.R1.H3.R1` -/

private def minFcapD1 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let hi1 := min (W0 / 2) (L / 4)
    let vals : List ℕ :=
      (List.range (hi1 + 1)).flatMap fun n1 =>
        let n3_min := 4 * W0 - L - 3 * n1
        let n3_max := W0 - n1
        if n3_max < n3_min then []
        else
          (List.range (n3_max - n3_min + 1)).map fun k =>
            let n3 := n3_min + k
            (4 * n1 * n1 + W0 * n3) - (2 * n1 * min n1 n3 + 4 * n1 + 2 * n3)
    match vals with
    | [] => 0
    | v :: vs => vs.foldl min v

private def minFcapD2 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let c1 := (4 * W0 - L + 2) / 3
    6 * c1 * c1 - 8 * c1

private def chordBound (m d W0 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then min (eCSharp m d) (2 * L + ((m - 3) * L - minFcapD1 L W0) / 2)
  else if d = 2 then min (eCSharp m d) (2 * L + ((m - 4) * L - minFcapD2 L W0) / 2)
  else eCSharp m d

private def eC10_11 (m d W0 : ℕ) : ℕ :=
  if m = 10 ∧ d = 1 ∧ W0 = 3 then 49
  else if m = 10 ∧ d = 1 ∧ W0 = 4 then 43
  else if m = 10 ∧ d = 1 ∧ W0 = 5 then 39
  else if m = 10 ∧ d = 2 ∧ W0 = 3 then 40
  else if m = 10 ∧ d = 2 ∧ W0 = 4 then 36
  else if m = 11 ∧ d = 1 ∧ W0 = 2 then 71
  else if m = 11 ∧ d = 1 ∧ W0 = 3 then 60
  else if m = 11 ∧ d = 1 ∧ W0 = 4 then 52
  else if m = 11 ∧ d = 1 ∧ W0 = 5 then 44
  else if m = 11 ∧ d = 1 ∧ W0 = 6 then 42
  else if m = 11 ∧ d = 2 ∧ W0 = 3 then 50
  else if m = 11 ∧ d = 2 ∧ W0 = 4 then 43
  else if m = 11 ∧ d = 2 ∧ W0 = 5 then 26
  else chordBound m d W0

private def isDfreeMask (L d mask : ℕ) : Bool :=
  (List.range L).all fun x =>
    if (mask >>> x) &&& 1 == 1 then
      (List.range d).all fun j =>
        let t := j + 2
        ((mask >>> ((x + t) % L)) &&& 1 == 0)
    else true

private def popcntL (L mask : ℕ) : ℕ :=
  (List.range L).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0

private def exactMaxT (L d : ℕ) (forb : ℕ → Bool) (wS : ℕ) : ℕ :=
  let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
  let sMasks := allDfree.filter fun m =>
    popcntL L m == wS && (wS == 0 || (m &&& 1 == 1))
  sMasks.foldl (fun best sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      let ok := (List.range L).all fun s =>
        if (sm >>> s) &&& 1 == 1 then !forb ((s + L - t) % L) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    let bestT := allDfree.foldl (fun b tm =>
      if (tm &&& allowedT) == tm then max b (popcntL L tm) else b) 0
    max best bestT) 0

private def isCherry10_11 (m d W0 : ℕ) : Bool :=
  (m == 10 && ((d == 1 && (W0 == 2 || W0 == 3 || W0 == 4 || W0 == 5)) ||
               (d == 2 && W0 == 4) || (d == 3 && W0 == 4))) ||
  (m == 11 && ((d == 1 && (W0 == 2 || W0 == 4 || W0 == 5 || W0 == 6)) ||
               (d == 3 && W0 == 4)))

private def CherrySlice (m_target : ℕ) (pred : ℕ → ℕ → Bool) : Prop :=
  Top2CoreEngine → BipGHLM → JacksonVZ → TradeoffAndZipperEngines →
    ∀ (d W0 : ℕ), 1 ≤ d → d ≤ 7 → W0 ≤ dCSharp m_target d → pred d W0 = true →
    (∃ (R : SimpleGraph (Fin (3 * m_target - 1 - d) ⊕ Fin (3 * m_target - 2 - d)))
       (w : Fin (3 * m_target - 1 - d) ⊕ Fin (3 * m_target - 2 - d) → ℕ),
      (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (∀ k : ℕ, m_target ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
      (∀ v, w v ≤ W0) ∧
      (4 * m_target - 1) * (4 * m_target - 2) ≤ 3 * (eC10_11 m_target d W0 +
        (Finset.univ.filter fun p : Fin (3 * m_target - 1 - d) × Fin (3 * m_target - 2 - d) =>
          R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, w v) ∧
      (∀ x y, x ≠ y → x.isLeft = y.isLeft →
        ∀ forb : ℕ → Bool,
          (∀ r : ℕ, r < m_target + d → forb r = true →
            ∃ h : ℕ, m_target ≤ h ∧ h < m_target + d ∧
              ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m_target + d - r) + 1 = h) ∧
                ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
          w y ≤ exactMaxT (m_target + d) d forb (w x)) ∧
      (∀ x y, x.isLeft → y.isRight →
        ∀ forb : ℕ → Bool,
          (∀ r : ℕ, r < m_target + d → forb r = true →
            ∃ h : ℕ, m_target ≤ h ∧ h < m_target + d ∧
              ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m_target + d - r) = h)) ∧
                ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
          w y ≤ exactMaxT (m_target + d) d forb (w x) ∧
          w x ≤ exactMaxT (m_target + d) d (fun r => forb ((m_target + d - r) % (m_target + d))) (w y))) →
    False

private def pred11b (d W0 : ℕ) : Bool := (d == 1 && W0 == 6) || (d == 3 && W0 == 4)
private def pred11b1 (d W0 : ℕ) : Bool := d == 1 && W0 == 6
private def pred11b2 (d W0 : ℕ) : Bool := d == 3 && W0 == 4


private def StageClose_11 (W0 delta c_num u_min : ℕ) (env : List ℕ) : Prop :=
  BipGHLM → TradeoffAndZipperEngines →
  ∀ {R : SimpleGraph (Fin 31 ⊕ Fin 30)} {w : Fin 31 ⊕ Fin 30 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ v, w v ≤ W0) →
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 12 1 forb (w x)) →
    (∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 12 1 forb (w x) ∧ w x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w y)) →
    ∀ {K : Finset (Fin 31 ⊕ Fin 30)}, 4 ≤ K.card →
      (R.induce (K : Set _)).Connected →
      (∀ x : (K : Set (Fin 31 ⊕ Fin 30)), ((R.induce (K : Set (Fin 31 ⊕ Fin 30))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card) →
      ∀ {u : Fin 31 ⊕ Fin 30 → ℕ},
        (∀ v ∈ K, u_min ≤ u v) →
        phi2 K u < 10000 * bipEdgesIn R K →
        (∀ v ∈ K, c_num ≤ u v + env.getD (w v) 0 + 0) →
        min (Finset.univ.filter fun x : Fin 31 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 30 => Sum.inr y ∈ K).card ≤ 10 →
        False

private def Stages23_11_1_6 : Prop :=
  StageClose_11 6 6 92493 50044 [3876, 10000, 20000, 30000, 40000, 40000, 42449] ∧
  StageClose_11 6 7 92320 60227 [5602, 10000, 20000, 30000, 30000, 30000, 32093]

private def BoxWithStages_11_1_6 : Prop :=
  StageClose_11 6 4 92881 32881 [0, 10000, 20000, 30000, 40000, 50000, 60000] →
  StageClose_11 6 5 92698 40014 [1829, 10000, 20000, 30000, 40000, 50000, 52684] →
  Stages23_11_1_6 →
  CherrySlice 11 pred11b1


private def checkSameTradeTable (m d W k l0_min l0_max : ℕ) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    (List.range (l0_max + 1 - l0_min)).all fun di =>
      let l0 := l0_min + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
      decide (min W (exactMaxT L d forb wS) ≤ tbl.getD wS 0)

private def checkOppTradeTable (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    (List.range (l0_max + 1 - l0_min)).all fun di =>
      let l0 := l0_min + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          (if hasEdge then decide (1 + r + 1 = h ∨ (0 < r ∧ 1 + (L - r) = h)) else false) ||
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ (0 < r ∧ len + (L - r) = h)))
      decide (min W (exactMaxT L d forb wS) ≤ tbl.getD wS 0 ∧
              min W (exactMaxT L d (fun r => forb ((L - r) % L)) wS) ≤ tbl.getD wS 0)

private def zhTbls_1_6 : List (List ℕ) := [[6, 6, 6, 6, 6, 6, 6], [6, 5, 5, 4, 4, 2, 0], [6, 5, 5, 4, 4, 2, 0], [6, 4, 3, 3, 1, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 2, 2, 0, 0, 0, 0], [6, 1, 0, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0, 0]]
private def st2cA_1_6 (a0 t0 : ℕ) : List ℕ := match a0, t0 with
  | 2, 2 => [6, 5, 5, 4, 4, 2, 0]
  | 3, 3 => [6, 5, 5, 4, 4, 2, 0]
  | 4, 3 => [6, 5, 5, 4, 4, 2, 0]
  | 4, 4 => [6, 4, 3, 3, 1, 0, 0]
  | 5, 4 => [6, 4, 4, 3, 2, 0, 0]
  | 5, 5 => [6, 3, 2, 1, 0, 0, 0]
  | 6, 4 => [6, 5, 4, 4, 4, 1, 0]
  | 6, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 6, 6 => [6, 3, 2, 1, 0, 0, 0]
  | 7, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 8, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 8, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 8, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 8, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 9, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 9 => [6, 2, 2, 0, 0, 0, 0]
  | 10, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 10, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 9 => [6, 2, 2, 0, 0, 0, 0]
  | 10, 10 => [6, 1, 0, 0, 0, 0, 0]
  | _, _ => [6, 6, 6, 6, 6, 6, 6]
private def st2cY_1_6 (a0 t0 : ℕ) : List ℕ := match a0, t0 with
  | 2, 2 => [6, 6, 6, 6, 6, 6, 6]
  | 3, 3 => [6, 5, 5, 4, 4, 2, 0]
  | 4, 3 => [6, 5, 5, 4, 4, 2, 0]
  | 4, 4 => [6, 4, 4, 3, 2, 0, 0]
  | 5, 4 => [6, 5, 4, 4, 4, 1, 0]
  | 5, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 6, 4 => [6, 5, 4, 4, 4, 1, 0]
  | 6, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 6, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 8, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 8, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 8, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 8, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 9, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 9 => [6, 2, 2, 0, 0, 0, 0]
  | 10, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 10, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 9 => [6, 2, 2, 0, 0, 0, 0]
  | 10, 10 => [6, 1, 0, 0, 0, 0, 0]
  | _, _ => [6, 6, 6, 6, 6, 6, 6]

private def stA_1_6_5 (s : ℕ) : List ℕ := match s with
  | 5 => [6, 3, 2, 1, 0, 0, 0]
  | 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7 => [6, 4, 4, 2, 2, 0, 0]
  | 8 => [6, 4, 4, 2, 2, 0, 0]
  | 9 => [6, 4, 4, 2, 2, 0, 0]
  | 10 => [6, 4, 4, 2, 2, 0, 0]
  | _ => [6, 6, 6, 6, 6, 6, 6]
private def stY_1_6_5 (s : ℕ) : List ℕ := match s with
  | 5 => [6, 4, 4, 2, 2, 0, 0]
  | 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7 => [6, 4, 4, 2, 2, 0, 0]
  | 8 => [6, 4, 4, 2, 2, 0, 0]
  | 9 => [6, 4, 4, 2, 2, 0, 0]
  | 10 => [6, 4, 4, 2, 2, 0, 0]
  | _ => [6, 6, 6, 6, 6, 6, 6]
private def oa_1_6_5 (s : ℕ) : List ℕ := match s with
  | 5 => [6, 4, 3, 2, 1, 0, 0]
  | 6 => [6, 4, 4, 3, 2, 0, 0]
  | 7 => [6, 4, 4, 3, 2, 0, 0]
  | 8 => [6, 4, 4, 3, 2, 0, 0]
  | 9 => [6, 4, 4, 3, 2, 0, 0]
  | 10 => [6, 4, 4, 3, 2, 0, 0]
  | _ => [6, 6, 6, 6, 6, 6, 6]
private def ojRaw_1_6_5 (s : ℕ) : List ℕ := match s with
  | 5 => [6, 2, 2, 0, 0, 0, 0]
  | 6 => [6, 4, 2, 1, 1, 0, 0]
  | 7 => [6, 4, 2, 1, 1, 0, 0]
  | 8 => [6, 4, 2, 1, 1, 0, 0]
  | 9 => [6, 4, 4, 2, 2, 0, 0]
  | 10 => [6, 4, 4, 2, 2, 0, 0]
  | _ => [6, 6, 6, 6, 6, 6, 6]

private def ZhSt2cTables : Prop :=
  (∀ (kk : ℕ), 1 ≤ kk → kk ≤ 10 → checkSameTradeTable 11 1 6 kk 1 1 (zhTbls_1_6.getD kk []) = true) ∧
  (∀ (a0 t0 : ℕ), t0 ≤ a0 → a0 ≤ 10 → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
    checkSameTradeTable 11 1 6 (t0 - 1) 1 (a0 - t0 + 1) (st2cA_1_6 a0 t0) = true ∧
    checkSameTradeTable 11 1 6 (t0 - 1) 1 (a0 - t0 + 2) (st2cY_1_6 a0 t0) = true)

private def DwdTables : Prop :=
  ∀ (s : ℕ) (hs1 : 5 ≤ s) (hsm : s ≤ 10),
    checkSameTradeTable 11 1 6 (5 - 1) 1 (s - (5 - 1)) (stA_1_6_5 s) = true ∧
    checkSameTradeTable 11 1 6 (5 - 1) 1 (s - (5 - 1) + 1) (stY_1_6_5 s) = true ∧
    checkOppTradeTable 11 1 6 (5 - 1) 2 (s - (5 - 1) + 1) false (oa_1_6_5 s) = true ∧
    checkOppTradeTable 11 1 6 (5 - 1) 2 (s - (5 - 1) + 1) true (ojRaw_1_6_5 s) = true

private def StageWithTables : Prop :=
  ZhSt2cTables → DwdTables → StageClose_11 6 5 92698 40014 [1829, 10000, 20000, 30000, 40000, 50000, 52684]


private def StageClose_11_Big (W0 delta c_num u_min b_lo b_hi : ℕ) (env : List ℕ) : Prop :=
  BipGHLM → TradeoffAndZipperEngines →
  ∀ {R : SimpleGraph (Fin 31 ⊕ Fin 30)} {w : Fin 31 ⊕ Fin 30 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ v, w v ≤ W0) →
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 12 1 forb (w x)) →
    (∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 12 1 forb (w x) ∧ w x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w y)) →
    ∀ {K : Finset (Fin 31 ⊕ Fin 30)}, 4 ≤ K.card →
      (R.induce (K : Set _)).Connected →
      (∀ x : (K : Set (Fin 31 ⊕ Fin 30)), ((R.induce (K : Set (Fin 31 ⊕ Fin 30))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card) →
      ∀ {u : Fin 31 ⊕ Fin 30 → ℕ},
        (∀ v ∈ K, u_min ≤ u v) →
        phi2 K u < 10000 * bipEdgesIn R K →
        (∀ v ∈ K, c_num ≤ u v + env.getD (w v) 0 + 0) →
        min (Finset.univ.filter fun x : Fin 31 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 30 => Sum.inr y ∈ K).card ≤ 10 →
        b_lo ≤ max (Finset.univ.filter fun x : Fin 31 => Sum.inl x ∈ K).card
                   (Finset.univ.filter fun y : Fin 30 => Sum.inr y ∈ K).card →
        max (Finset.univ.filter fun x : Fin 31 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 30 => Sum.inr y ∈ K).card ≤ b_hi →
        False

private def StageWithTables_Big (b_lo b_hi : ℕ) : Prop :=
  ZhSt2cTables → DwdTables → StageClose_11_Big 6 5 92698 40014 b_lo b_hi [1829, 10000, 20000, 30000, 40000, 50000, 52684]

/-- `H1`: Stage big-side slice `0 ≤ big ≤ 24`. -/
def H1 : Prop := StageWithTables_Big 0 24

/-- `H2`: Stage big-side slice `25 ≤ big ≤ 27`. -/
def H2 : Prop := StageWithTables_Big 25 27

/-- `H3`: Stage big-side slice `28 ≤ big ≤ 29`. -/
def H3 : Prop := StageWithTables_Big 28 29

/-- `H4`: Stage big-side slice `30 ≤ big ≤ 31`. -/
def H4 : Prop := StageWithTables_Big 30 31

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 hzh hdwd hghlm htz R w hRb hw hsame hopp K hK4 hKc hK2c hdeg u hu_min hphi hpw hs_le
  set big := max (Finset.univ.filter fun x : Fin 31 => Sum.inl x ∈ K).card
                 (Finset.univ.filter fun y : Fin 30 => Sum.inr y ∈ K).card
  have hbig_le : big ≤ 31 := max_le ((Finset.card_le_univ _).trans (by simp))
    ((Finset.card_le_univ _).trans (by simp))
  by_cases hc0 : big ≤ 24
  · exact h1 hzh hdwd hghlm htz hRb hw hsame hopp hK4 hKc hK2c hdeg hu_min hphi hpw hs_le (Nat.zero_le big) hc0
  ·
    by_cases hc1 : big ≤ 27
    · exact h2 hzh hdwd hghlm htz hRb hw hsame hopp hK4 hKc hK2c hdeg hu_min hphi hpw hs_le (by omega) hc1
    ·
      by_cases hc2 : big ≤ 29
      · exact h3 hzh hdwd hghlm htz hRb hw hsame hopp hK4 hKc hK2c hdeg hu_min hphi hpw hs_le (by omega) hc2
      ·
        exact h4 hzh hdwd hghlm htz hRb hw hsame hopp hK4 hKc hK2c hdeg hu_min hphi hpw hs_le (by omega) hbig_le

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
