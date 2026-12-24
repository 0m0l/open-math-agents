import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H4.R1`

4-way `big` cell split of `b13_1_6_s0` (`s = 12`): `≤ 22`, `23..27`, `28..32`, `33..37`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1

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

private def eC12_13 (m d W0 : ℕ) : ℕ :=
  if m = 12 ∧ d = 1 ∧ W0 = 3 then 71
  else if m = 12 ∧ d = 1 ∧ W0 = 4 then 64
  else if m = 12 ∧ d = 1 ∧ W0 = 5 then 54
  else if m = 12 ∧ d = 1 ∧ W0 = 6 then 46
  else if m = 12 ∧ d = 2 ∧ W0 = 4 then 53
  else if m = 12 ∧ d = 2 ∧ W0 = 5 then 46
  else if m = 13 ∧ d = 1 ∧ W0 = 3 then 83
  else if m = 13 ∧ d = 1 ∧ W0 = 4 then 74
  else if m = 13 ∧ d = 1 ∧ W0 = 5 then 63
  else if m = 13 ∧ d = 1 ∧ W0 = 6 then 58
  else if m = 13 ∧ d = 2 ∧ W0 = 4 then 63
  else if m = 13 ∧ d = 2 ∧ W0 = 5 then 51
  else if m = 13 ∧ d = 2 ∧ W0 = 6 then 48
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

private def isCherry12_13 (m d W0 : ℕ) : Bool :=
  (m == 12 && d == 1 && (W0 == 5 || W0 == 6)) || (m == 13 && d == 1 && W0 == 6)

private def eDegen (a b t : ℕ) : ℕ :=
  let n := a + b
  let d0 := t - 1
  if n ≤ 2 * d0 then (n / 2) * ((n + 1) / 2) else d0 * (n - d0)

private def sideABound (s aS delta da MA MSA : ℕ) (env stA stA_in : List ℕ) (ojMY : ℕ) : ℕ :=
  let remA := s - aS
  let v_norm := (List.range (min da aS + 1)).foldl (fun acc da1 =>
    let da2 := da - da1
    if da2 ≤ remA then
      let aS2 := aS - da1
      let remA2 := remA - da2
      let v_in := if aS2 > 0 then env.getD MSA 0 + (aS2 - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0
      let v_out :=
        if (MSA = MA ∧ aS > 0) ∨ remA2 = 0 then remA2 * env.getD (min MA (stA.getD MA 0)) 0
        else env.getD MA 0 + (remA2 - 1) * env.getD (min MA (stA.getD MA 0)) 0
      max acc (v_in + v_out)
    else acc) 0
  let c_oj := env.getD (min MA ojMY) 0
  let n_hi := min (s - da) (s - delta)
  let n_lo := (s - da) - n_hi
  let v_oj := if n_hi = 0 then n_lo * c_oj else env.getD MA 0 + (n_hi - 1) * env.getD (min MA (stA.getD MA 0)) 0 + n_lo * c_oj
  min v_norm v_oj

private def sideYBoundTernary (big b1 b2 delta dy MY M1 M2 : ℕ)
    (env stY st1 st2 : List ℕ) (ojMA : ℕ) : ℕ :=
  let p1 := b1 - b2
  let p0 := big - b1
  let v_norm := (List.range (min dy b2 + 1)).foldl (fun acc1 dy2 =>
    let rem_d := dy - dy2
    (List.range (min rem_d p1 + 1)).foldl (fun acc2 dy1 =>
      let dy0 := rem_d - dy1
      if dy0 ≤ p0 then
        let n2 := b2 - dy2
        let n1 := p1 - dy1
        let n0 := p0 - dy0
        let v2 := if n2 > 0 then env.getD M2 0 + (n2 - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0
        let v1 :=
          if (M2 = M1 ∧ b2 > 0) ∨ n1 = 0 then n1 * env.getD (min M1 (st1.getD M1 0)) 0
          else env.getD M1 0 + (n1 - 1) * env.getD (min M1 (st1.getD M1 0)) 0
        let v0 :=
          if (M1 = MY ∧ b1 > 0) ∨ n0 = 0 then n0 * env.getD (min MY (stY.getD MY 0)) 0
          else env.getD MY 0 + (n0 - 1) * env.getD (min MY (stY.getD MY 0)) 0
        max acc2 (v2 + v1 + v0)
      else acc2) acc1) 0
  let c_oj := env.getD (min MY ojMA) 0
  let n_hi := min (big - dy) (big - delta)
  let n_lo := (big - dy) - n_hi
  let v_oj := if n_hi = 0 then n_lo * c_oj else env.getD MY 0 + (n_hi - 1) * env.getD (min MY (stY.getD MY 0)) 0 + n_lo * c_oj
  min v_norm v_oj

private def checkSwSplitTernaryLe (s big aS b1 b2 delta W0 req_max : ℕ) (fullS : Bool)
    (env stA stY oa oj_cap stA_in st1 st2 : List ℕ) (cap : ℕ) : Bool :=
  (List.range (W0 + 1)).all fun MA =>
    (List.range (W0 + 1)).all fun MY =>
      if req_max ≤ max MA MY ∧ MY ≤ oa.getD MA 0 ∧ MA ≤ oa.getD MY 0 then
        (List.range (min 2 s + 1)).all fun da =>
          let dy := 2 - da
          if dy ≤ big then
            let ojMY := oj_cap.getD MY W0
            let ojMA := oj_cap.getD MA W0
            (if aS = 0 then [0] else if aS = s then [MA] else List.range (MA + 1)).all fun MSA =>
              let vA := sideABound s aS delta da MA MSA env stA stA_in ojMY
              (if b1 = 0 then [0] else if b1 = big then [MY] else List.range (MY + 1)).all fun M1 =>
                (if b2 = 0 then [0] else if b2 = b1 then [M1] else List.range (M1 + 1)).all fun M2 =>
                  if !fullS || aS = 0 || b2 = 0 || (M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0) then
                    decide (vA + sideYBoundTernary big b1 b2 delta dy MY M1 M2 env stY st1 st2 ojMA ≤ cap)
                  else true
          else true
      else true

private def Case1PairWitEngine : Prop :=
  (∀ {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (t : ℕ) (ht : 1 ≤ t),
    ∃ S : Finset (Fin a ⊕ Fin b),
      (∀ v ∈ S, t ≤ (S.filter (H.Adj v)).card) ∧
      (S.Nonempty → bipEdgesIn H Finset.univ ≤ bipEdgesIn H S + (t - 1) * (a + b - S.card)) ∧
      (S = ∅ → bipEdgesIn H Finset.univ ≤ eDegen a b t)) ∧
  (∀ {a b t : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ht2 : 2 ≤ t) (htb : t ≤ b) (h2t : a + 2 ≤ 2 * t)
    (hdegA : ∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin b, t ≤ (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y)).card),
    H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected) ∧
  (∀ {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (Sum.inl x) (Sum.inr y))
    {y1 y2 : Fin b} (hy1 : y1 ∈ SB) (hy2 : y2 ∈ SB) (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card) (hkB : k ≤ SB.card - 1),
    ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k) ∧
  (∀ {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (Sum.inl x) (Sum.inr y))
    {x1 x2 : Fin a} (hx1 : x1 ∈ SA) (hx2 : x2 ∈ SA) (hx12 : x1 ≠ x2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card - 1) (hkB : k ≤ SB.card),
    ∃ P : H.Walk (Sum.inl x1) (Sum.inl x2), P.IsPath ∧ P.length = 2 * k) ∧
  (∀ {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ha6 : 6 ≤ a) (hb : 2 * a - 1 ≤ b)
    (hdegA : ∀ x : Fin a, a - 1 ≤ (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin b, a - 1 ≤ (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y)).card)
    {y1 y2 : Fin b} (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hka : k ≤ a - 1),
    ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k) ∧
  (∀ {s big delta W0 req_max cap : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {wY : Fin big → ℕ} {costA : Fin s → ℕ} {costY : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env stA stY oa oj_cap stA_in st1 st2 : List ℕ) (fullS : Bool)
    (hcostA : ∀ x, costA x ≤ env.getD (wA x) 0)
    (hcostY : ∀ y, costY y ≤ env.getD (wY y) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (hfullS : fullS = true → ∀ x ∈ SA, ∀ y ∈ S2, H.Adj (Sum.inl x) (Sum.inr y))
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (hchk : checkSwSplitTernaryLe s big SA.card S1.card S2.card delta W0 req_max fullS env stA stY oa oj_cap stA_in st1 st2 cap = true),
    (∑ x ∈ Finset.univ \ DA, costA x) + (∑ y ∈ Finset.univ \ DY, costY y) ≤ cap)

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

private def checkCherry3ConnTable (m d delta : ℕ) (tbl : List ℕ) : Bool :=
  let k := delta - 2
  let lmax := m - 2 - (k - 1)
  (List.range tbl.length).all fun wS =>
    (List.range lmax).all fun di =>
      let l0 := 1 + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h) ||
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
      decide (exactMaxT L d forb wS ≤ tbl.getD wS 0)

private def sameList_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [(1, 6, 1, 1, 1, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 2, 1, 1, [6, 6, 6, 6, 6, 4, 4]), (1, 6, 3, 1, 1, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 1, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 5, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 6, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 7, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 8, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 10, 1, 1, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 11, 1, 1, [6, 1, 0, 0, 0, 0, 0]), (1, 6, 12, 1, 1, [6, 0, 0, 0, 0, 0, 0]), (1, 6, 1, 1, 2, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 2, 1, 2, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 2, 1, 3, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 3, 1, 2, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 3, 1, 3, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 3, 1, 4, [6, 6, 6, 5, 4, 3, 2]), (1, 6, 4, 1, 3, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 5, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 1, 4, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 5, 1, 3, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 1, 5, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 5, 1, 4, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 3, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 5, 1, 5, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 4, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 3, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 2, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 5, 1, 6, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 5, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 4, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 3, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 2, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 6, 1, 6, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 5, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 4, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 3, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 10, 1, 2, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 1, 7, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 6, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 5, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 4, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 10, 1, 3, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 11, 1, 2, [6, 1, 0, 0, 0, 0, 0]), (1, 6, 4, 1, 6, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 4, 1, 7, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 8, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 9, [6, 5, 4, 4, 4, 1, 0])]

private def oppList_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ) :=
  [(1, 6, 4, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 4, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 4, 2, 3, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 2, 3, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 4, 2, 4, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 4, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 5, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 5, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 6, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 6, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 7, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 7, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 8, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 8, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 9, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 9, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 6, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 2, 3, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 3, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 4, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 4, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 5, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 5, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 6, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 6, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 7, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 7, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 8, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 8, 2, 3, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 3, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 8, 2, 4, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 4, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 8, 2, 5, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 5, true, [6, 2, 2, 0, 0, 0, 0])]

private def ch3List_13 : List (ℕ × ℕ × List ℕ) :=
  [(1, 5, [6, 6, 6, 5, 4, 3, 2]), (1, 7, [6, 4, 2, 1, 1, 0, 0])]

private def TradeTables_13 : Prop :=
  (∀ i : ℕ, i < sameList_13.length →
    let p := sameList_13.getD i (1, 0, 0, 0, 0, [])
    checkSameTradeTable 13 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = true) ∧
  (∀ i : ℕ, i < oppList_13.length →
    let p := oppList_13.getD i (1, 0, 0, 0, 0, false, [])
    checkOppTradeTable 13 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = true) ∧
  (∀ i : ℕ, i < ch3List_13.length →
    let p := ch3List_13.getD i (1, 0, [])
    checkCherry3ConnTable 13 p.1 p.2.1 p.2.2 = true)

private def CherryForMWithTT_13 : Prop :=
  TradeTables_13 → Case1PairWitEngine → Top2CoreEngine → BipGHLM → JacksonVZ → TradeoffAndZipperEngines →
    ∀ (d W0 : ℕ), 1 ≤ d → d ≤ 7 → W0 ≤ dCSharp 13 d → isCherry12_13 13 d W0 = true →
    (∃ (R : SimpleGraph (Fin (3 * 13 - 1 - d) ⊕ Fin (3 * 13 - 2 - d)))
       (w : Fin (3 * 13 - 1 - d) ⊕ Fin (3 * 13 - 2 - d) → ℕ),
      (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (∀ k : ℕ, 13 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
      (∀ v, w v ≤ W0) ∧
      (4 * 13 - 1) * (4 * 13 - 2) ≤ 3 * (eC12_13 13 d W0 +
        (Finset.univ.filter fun p : Fin (3 * 13 - 1 - d) × Fin (3 * 13 - 2 - d) =>
          R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, w v) ∧
      (∀ x y, x ≠ y → x.isLeft = y.isLeft →
        ∀ forb : ℕ → Bool,
          (∀ r : ℕ, r < 13 + d → forb r = true →
            ∃ h : ℕ, 13 ≤ h ∧ h < 13 + d ∧
              ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (13 + d - r) + 1 = h) ∧
                ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
          w y ≤ exactMaxT (13 + d) d forb (w x)) ∧
      (∀ x y, x.isLeft → y.isRight →
        ∀ forb : ℕ → Bool,
          (∀ r : ℕ, r < 13 + d → forb r = true →
            ∃ h : ℕ, 13 ≤ h ∧ h < 13 + d ∧
              ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (13 + d - r) = h)) ∧
                ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
          w y ≤ exactMaxT (13 + d) d forb (w x) ∧
          w x ≤ exactMaxT (13 + d) d (fun r => forb ((13 + d - r) % (13 + d))) (w y))) →
    False

private def StageClose_13 (W0 delta c_num u_min : ℕ) (env : List ℕ) : Prop :=
  TradeTables_13 → Case1PairWitEngine → BipGHLM → TradeoffAndZipperEngines →
  ∀ {R : SimpleGraph (Fin 37 ⊕ Fin 36)} {w : Fin 37 ⊕ Fin 36 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ v, w v ≤ W0) →
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (14 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 14 1 forb (w x)) →
    (∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (14 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 14 1 forb (w x) ∧ w x ≤ exactMaxT 14 1 (fun r => forb ((14 - r) % 14)) (w y)) →
    ∀ {K : Finset (Fin 37 ⊕ Fin 36)}, 4 ≤ K.card →
      (R.induce (K : Set _)).Connected →
      (∀ x : (K : Set (Fin 37 ⊕ Fin 36)), ((R.induce (K : Set (Fin 37 ⊕ Fin 36))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card) →
      ∀ {u : Fin 37 ⊕ Fin 36 → ℕ},
        (∀ v ∈ K, u_min ≤ u v) →
        phi2 K u < 10000 * bipEdgesIn R K →
        (∀ v ∈ K, c_num ≤ u v + env.getD (w v) 0 + 0) →
        min (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ 12 →
        False

private def StageClose_13_Band (lo hi W0 delta c_num u_min : ℕ) (env : List ℕ) : Prop :=
  TradeTables_13 → Case1PairWitEngine → BipGHLM → TradeoffAndZipperEngines →
  ∀ {R : SimpleGraph (Fin 37 ⊕ Fin 36)} {w : Fin 37 ⊕ Fin 36 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ v, w v ≤ W0) →
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (14 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 14 1 forb (w x)) →
    (∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (14 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 14 1 forb (w x) ∧ w x ≤ exactMaxT 14 1 (fun r => forb ((14 - r) % 14)) (w y)) →
    ∀ {K : Finset (Fin 37 ⊕ Fin 36)}, 4 ≤ K.card →
      (R.induce (K : Set _)).Connected →
      (∀ x : (K : Set (Fin 37 ⊕ Fin 36)), ((R.induce (K : Set (Fin 37 ⊕ Fin 36))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card) →
      ∀ {u : Fin 37 ⊕ Fin 36 → ℕ},
        (∀ v ∈ K, u_min ≤ u v) →
        phi2 K u < 10000 * bipEdgesIn R K →
        (∀ v ∈ K, c_num ≤ u v + env.getD (w v) 0 + 0) →
        lo ≤ min (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card →
        min (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ hi →
        False

private def StageClose_13_Cell (slo shi blo bhi W0 delta c_num u_min : ℕ) (env : List ℕ) : Prop :=
  TradeTables_13 → Case1PairWitEngine → BipGHLM → TradeoffAndZipperEngines →
  ∀ {R : SimpleGraph (Fin 37 ⊕ Fin 36)} {w : Fin 37 ⊕ Fin 36 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ v, w v ≤ W0) →
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (14 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 14 1 forb (w x)) →
    (∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (14 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 14 1 forb (w x) ∧ w x ≤ exactMaxT 14 1 (fun r => forb ((14 - r) % 14)) (w y)) →
    ∀ {K : Finset (Fin 37 ⊕ Fin 36)}, 4 ≤ K.card →
      (R.induce (K : Set _)).Connected →
      (∀ x : (K : Set (Fin 37 ⊕ Fin 36)), ((R.induce (K : Set (Fin 37 ⊕ Fin 36))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card) →
      ∀ {u : Fin 37 ⊕ Fin 36 → ℕ},
        (∀ v ∈ K, u_min ≤ u v) →
        phi2 K u < 10000 * bipEdgesIn R K →
        (∀ v ∈ K, c_num ≤ u v + env.getD (w v) 0 + 0) →
        slo ≤ min (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card →
        min (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ shi →
        blo ≤ max (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card →
        max (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ bhi →
        False

/-- `H1`: `s = 12`, `big ≤ 22`. -/
def H1 : Prop := StageClose_13_Cell 12 12 0 22 6 5 109859 49859 [0, 10000, 20000, 30000, 40000, 50000, 60000]

/-- `H2`: `s = 12`, `23 ≤ big ≤ 27`. -/
def H2 : Prop := StageClose_13_Cell 12 12 23 27 6 5 109859 49859 [0, 10000, 20000, 30000, 40000, 50000, 60000]

/-- `H3`: `s = 12`, `28 ≤ big ≤ 32`. -/
def H3 : Prop := StageClose_13_Cell 12 12 28 32 6 5 109859 49859 [0, 10000, 20000, 30000, 40000, 50000, 60000]

/-- `H4`: `s = 12`, `33 ≤ big ≤ 37`. -/
def H4 : Prop := StageClose_13_Cell 12 12 33 37 6 5 109859 49859 [0, 10000, 20000, 30000, 40000, 50000, 60000]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 hTT hWit hghlm htz R w hRb hw hsame hopp K hK4 hKc hK2c hdeg u hu_min hphi hpw hslo hshi
  have hmax : max (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
                  (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ 37 := by
    have hA : (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card ≤ 37 := (Finset.card_le_univ _).trans (by simp)
    have hB : (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ 36 := (Finset.card_le_univ _).trans (by simp)
    omega
  by_cases hb1 : max (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
                     (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ 22
  · exact h1 hTT hWit hghlm htz hRb hw hsame hopp hK4 hKc hK2c hdeg hu_min hphi hpw hslo hshi (Nat.zero_le _) hb1
  · by_cases hb2 : max (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
                       (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ 27
    · exact h2 hTT hWit hghlm htz hRb hw hsame hopp hK4 hKc hK2c hdeg hu_min hphi hpw hslo hshi (by omega) hb2
    · by_cases hb3 : max (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
                         (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ 32
      · exact h3 hTT hWit hghlm htz hRb hw hsame hopp hK4 hKc hK2c hdeg hu_min hphi hpw hslo hshi (by omega) hb3
      · exact h4 hTT hWit hghlm htz hRb hw hsame hopp hK4 hKc hK2c hdeg hu_min hphi hpw hslo hshi (by omega) hmax

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
