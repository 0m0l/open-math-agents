import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Arithmetic adapted from the imported OMA reduction (Apache-2.0).
-- The window minimum is a parameter so the checked cache can be substituted.
-- The idea of packing the window values into six-bit fields is due to
-- @jmillertasirio, open-math-agents PR #352868.
namespace OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3

open SimpleGraph Finset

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

private def eC1C2EqualGen (m d : ℕ) : ℕ :=
  let L := m + d
  let smax := dCSharp m d
  let best :=
    ((List.range (smax + 1)).flatMap fun ns =>
      let zs := ((d + 1) * ns + 1) / 2
      let rem_s := L - (ns + zs)
      let a1 := min ns (L / 4)
      let b1 := ns - a1
      (List.range (smax + 1)).map fun nt =>
        let zt := ((d + 1) * nt + 1) / 2
        let rem_t := L - (nt + zt)
        let a2 := min nt (L / 4)
        let b2 := nt - a2
        let main := if L % 2 = 1 then ns * nt else 2 * (a1 * a2 + b1 * b2)
        main + d * (rem_s + rem_t)).foldl max 0
  2 * best

private def h41cPrimeCaseA (L : ℕ) : ℕ :=
  let M := (L - 1) / 2
  ((List.range (M + 1)).flatMap fun ns =>
    let zs := if ns ≥ 1 then ns + 1 else 0
    let rem_s := L - (ns + zs)
    (List.range (M + 1)).map fun nt =>
      if ns = M ∧ nt = M then 0
      else
        let zt := if nt ≥ 1 then nt + 1 else 0
        let rem_t := L - (nt + zt)
        ns * nt + rem_s + rem_t).foldl max 0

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

private def missBound (q c d : ℕ) : ℕ :=
  let span := d + 3
  c * (span / q) + min c (span % q)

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

private def chordBound (m d W0 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then min (eCSharp m d) (2 * L + ((m - 3) * L - minFcapD1 L W0) / 2)
  else if d = 2 then min (eCSharp m d) (2 * L + ((m - 4) * L - minFcapD2 L W0) / 2)
  else eCSharp m d

private def eC1C2EqualW (m d W1 W2 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    let base :=
      if L % 4 = 0 then (L * L) / 2
      else if L % 2 = 1 then ((L - 1) * (L - 1)) / 2
      else ((L - 2) * (L - 2)) / 2
    if L % 2 = 1 then
      let M := (L - 1) / 2
      let wmin := min W1 W2
      min base (2 * max (h41cPrimeCaseA L) (M * M - (M - wmin) * (M - wmin)))
    else base
  else eC1C2EqualGen m d

private def eC1C2Base (m d1 d2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b0 := min (2 * L2 * dCSharp m d1)
    (L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))
  if d1 = d2 then
    if d1 = 1 then
      let eq1 :=
        if L1 % 4 = 0 then (L1 * L1) / 2
        else if L1 % 2 = 1 then ((L1 - 1) * (L1 - 1)) / 2
        else ((L1 - 2) * (L1 - 2)) / 2
      min b0 eq1
    else min b0 (eC1C2EqualGen m d1)
  else
    let H := m - 1
    let z0 := if L1 % 2 = 0 then 2 else 1
    if 4 < H then
      let b1 := min b0 (2 * ((L2 * ((H * dCSharp m d1 + 2 * L1 - 3 * z0) / 2)) / H))
      let b2 :=
        if d1 = 1 ∧ d2 = 2 ∧ 3 ≤ H - 1 then
          min b1 (2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H))
        else b1
      if d1 = 1 ∧ d2 = 3 ∧ 4 ≤ H - 1 then
        let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
        min b2 (2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H))
      else b2
    else b0

private def e12EdgeBound (e12B : ℕ → ℕ → ℕ → ℕ) (m d1 d2 W1 W2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b0 := min (e12B m d1 d2) (2 * L2 * W1)
  if d1 = d2 then min b0 (min (2 * L1 * W2) (eC1C2EqualW m d1 W1 W2)) else b0

private def eC21_35 (m d W0 : ℕ) : ℕ :=
  if m = 21 ∧ d = 1 ∧ W0 = 10 then 180
  else if m = 23 ∧ d = 1 ∧ W0 = 8 then 252
  else if m = 23 ∧ d = 1 ∧ W0 = 9 then 248
  else if m = 23 ∧ d = 1 ∧ W0 = 10 then 236
  else if m = 23 ∧ d = 1 ∧ W0 = 11 then 193
  else if m = 23 ∧ d = 1 ∧ W0 = 12 then 168
  else chordBound m d W0

private def e12_21_35 (m d1 d2 : ℕ) : ℕ :=
  if m = 22 ∧ d1 = 1 ∧ d2 = 2 then 236
  else if m = 23 ∧ d1 = 1 ∧ d2 = 2 then 260
  else if m = 24 ∧ d1 = 1 ∧ d2 = 2 then 288
  else if m = 27 ∧ d1 = 1 ∧ d2 = 2 then 348
  else eC1C2Base m d1 d2

private def gapBound (L d k s1 : ℕ) : ℕ :=
  let n2 := (s1 + 1) / 2
  if L < (s1 - n2) + n2 * (d + 2) then 0 else
  let b1 := alphaIv (L - (s1 - n2) - (n2 - 1) * (d + 2) - k) d
  if k ≤ 2 * d + 2 ∧ 2 ≤ s1 then
    if d + 2 ≤ k then max b1 ((2 * (L - s1) - 2 * n2 * (k - d - 2)) / (d + 3))
    else max b1 ((2 * (L - s1) + 2 * (min s1 ((L - s1) / (d + 1))) * (d + 2 - k)) / (d + 3))
  else b1

private def tradeT (m d k s : ℕ) : ℕ :=
  let L := m + d
  if s = 0 then dCSharp m d
  else if dCSharp m d < s ∨ L ≤ k then 0
  else
    let b0 := min (dCSharp m d) (gapBound L d k s)
    let b1 := if 2 * d + 3 ≤ k ∧ k < L then min b0 ((2 * (L + 2 * d + 3 - k)) / (d + 3) - s) else b0
    let b2 := if d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < L then min b1 ((2 * L - (k - d) * s) / (d + 3)) else b1
    if d = 1 ∧ 3 ≤ k ∧ k < L ∧ 10 ≤ L then min b2 (L - k + 2 + L / (k - 1) - 2 * s) else b2

private def symStep (dmax : ℕ) (f : List ℕ) : List ℕ :=
  (List.range (dmax + 1)).map fun s1 =>
    if s1 = 0 then dmax
    else
      let hi := f.getD s1 0
      ((List.range hi).map (fun j => j + 1)).foldl
        (fun acc s2 => if s1 ≤ f.getD s2 0 then s2 else acc) 0

private def getF (m d k : ℕ) (y0_del : Bool) : List ℕ :=
  let L := m + d
  let dmax := dCSharp m d
  let f0 : List ℕ :=
    (List.range (dmax + 1)).map fun s1 =>
      if s1 = 0 then dmax
      else
        let v0 := if k < 3 then dmax else tradeT m d k s1
        if y0_del then
          if d = 1 then min v0 ((4 * L) / 5 - s1)
          else if d = 2 then min v0 ((2 * L) / 3 - s1)
          else v0
        else v0
  symStep dmax (symStep dmax f0)

private def m0OfF (f : List ℕ) (W : ℕ) : ℕ :=
  let Whi := min W (f.length - 1)
  ((List.range (Whi + 1)).find? (fun M0 =>
    (List.range (Whi - M0)).all (fun j => decide (f.getD (M0 + 1 + j) 0 ≤ M0)))).elim Whi id

private def excOfF (f : List ℕ) (W deg_pen : ℕ) : ℕ × ℕ :=
  let M0 := m0OfF f W
  let Whi := min W (f.length - 1)
  let best :=
    (List.range (Whi - M0)).foldl (fun acc j =>
      let w := M0 + 1 + j
      let fw := f.getD w 0
      let val := (w - M0) - deg_pen * (M0 - fw)
      max acc val) 0
  (M0, best)

private def insertSortedNat (x : ℕ) (l : List ℕ) : List ℕ :=
  (l.foldr (fun h (acc : List ℕ × List ℕ) =>
    if x < h then (x :: h :: acc.2, h :: acc.2)
    else if x = h then (h :: acc.2, h :: acc.2)
    else (h :: acc.1, h :: acc.2)) ([x], [])).1

private def sortDedupNat (xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => insertSortedNat x acc) []

private def mkIntervals (W : ℕ) (pts : List ℕ) : List (ℕ × ℕ) :=
  let st := pts.foldl (fun (acc : ℕ × List (ℕ × ℕ)) p =>
    if acc.1 ≤ p ∧ p ≤ W then (p + 1, acc.2 ++ [(acc.1, p)]) else acc) (1, [(0, 0)])
  if st.1 ≤ W then st.2 ++ [(st.1, W)] else st.2

private def kneserIntervals (κ : ℕ → ℕ → ℕ → ℕ → ℕ) (m d W : ℕ) : List (ℕ × ℕ) :=
  if W = 0 then [(0, 0)]
  else if W ≤ 8 then (0, 0) :: (List.range W).map (fun j => (j + 1, j + 1))
  else
    let L := m + d
    let jumps := (List.range (W - 1)).filterMap fun j =>
      let w := j + 2
      if κ m d (w - 1) (w - 1) + 3 ≤ κ m d w w then some (w - 1) else none
    let base1 := [L / 4, L / 3, (2 * L) / 5, (3 * L) / 7, W - 4, W - 2, W - 1, W] ++ jumps
    let pts1 := sortDedupNat (base1.filter fun x => decide (1 ≤ x ∧ x ≤ W))
    let pts :=
      if pts1.length ≤ 7 then pts1
      else
        let base2 := [L / 4, L / 3, (2 * L) / 5, W - 3, W - 1, W] ++ jumps.take 3
        let must := (sortDedupNat (base2.filter fun x => decide (1 ≤ x ∧ x ≤ W))).take 7
        sortDedupNat (must ++ [W])
    mkIntervals W pts

private def kneserWinCapR3 (κ : ℕ → ℕ → ℕ → ℕ → ℕ) (m d1 d2 d3 W0 W1 W2 : ℕ) : ℕ × ℕ :=
  let B := m - 3
  let ivs0 := kneserIntervals κ m d1 W0
  let ivs1 := kneserIntervals κ m d2 W1
  let ivs2 := kneserIntervals κ m d3 W2
  let scan := ivs0.foldl (fun (st0 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p0 =>
    let k0 := if 1 ≤ p0.1 then κ m d1 p0.1 p0.1 else 0
    ivs1.foldl (fun (st1 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p1 =>
      let k1 := if 1 ≤ p1.1 then κ m d2 p1.1 p1.1 else 0
      let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
      ivs2.foldl (fun (st2 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p2 =>
        let k2 := if 1 ≤ p2.1 then κ m d3 p2.1 p2.1 else 0
        if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
            decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
          (st2.1, (p0, p1, p2) :: st2.2)
        else
          (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st1) st0) (0, [])
  let W_cap := scan.1
  let high := scan.2.filter fun c => decide (W_cap < c.1.2 + c.2.1.2 + c.2.2.2)
  let conf (c c2 : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧
      B < κ m d1 c.1.1 c2.1.1 + κ m d2 c.2.1.1 c2.2.1.1) ||
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < κ m d1 c.1.1 c2.1.1 + κ m d3 c.2.2.1 c2.2.2.1) ||
    decide (1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < κ m d2 c.2.1.1 c2.2.1.1 + κ m d3 c.2.2.1 c2.2.2.1)
  let cliques : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) :=
    high.foldl (fun cls c =>
      (cls.foldr (fun cl (acc : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) × List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))) =>
        if cl.all (fun c2 => conf c c2) then
          ((c :: cl) :: acc.2, cl :: acc.2)
        else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).1) []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.1.2 + c.2.1.2 + c.2.2.2 - W_cap)) 0) 0
  (min (W0 + W1 + W2) W_cap, 2 * ex_side)

private def epsAllpairsTop1 (delta u_min a_max y_max : ℕ) : ℕ :=
  ([0, 1].flatMap fun eA =>
    [0, 1].flatMap fun eY =>
      let e := eA + eY
      if e = 0 then []
      else
        let y_lo := max 1 (delta - eY); let y_hi := y_max - eY
        let a_lo := max 1 (delta - eA); let a_hi := a_max - eA
        if y_hi < y_lo ∨ a_hi < a_lo then []
        else
          [a_lo, a_hi].flatMap fun a =>
            [y_lo, y_hi].map fun y =>
              let n1 := a + y
              if n1 ≤ 1 then 0
              else
                let lhs := 1000 * (eA * y + eY * a + eA * eY)
                let base := e * u_min
                if base < lhs then (lhs - base + (n1 - 2)) / (n1 - 1) else 0).foldl max 0

private def checkTcoresR3 (m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto : ℕ) : Bool :=
  let n_max := aR + yR
  let checkNoPeel (n_lo n_hi deg_lim : ℕ) : Bool :=
    if n_hi < n_lo then true
    else
      let p1_hi := min (2 * deg_lim) n_hi
      let ok1 := if n_lo ≤ p1_hi then
        [n_lo, p1_hi].all fun n =>
          decide (1000 * min (aR * yR) ((n * n) / 4) + lam * W * n < C * (n - 1))
        else true
      let p2_lo := max n_lo (2 * deg_lim)
      let ok2 := if p2_lo ≤ n_hi then
        ([p2_lo, n_hi].all fun n => decide (1000 * (deg_lim * (n - deg_lim)) + lam * W * n < C * (n - 1))) ||
        ([p2_lo, n_hi].all fun n => decide (1000 * (aR * yR) + lam * W * n < C * (n - 1)))
        else true
      ok1 && ok2
  if yR < t_auto then checkNoPeel (2 * delta) n_max yR
  else
    let ts := (List.range (yR + 1 - t_auto)).map (fun j => t_auto + j)
    let wsScan := ts.foldl (fun (st : ℕ × List ℕ) t =>
      let w1 := m0OfF (getF m d1 (t - 1) false) W1
      let w2 := m0OfF (getF m d2 (t - 1) false) W2
      let w3 := m0OfF (getF m d3 (t - 1) false) W3
      let cw := min st.1 (w1 + w2 + w3)
      (cw, st.2 ++ [cw])) (W, [])
    let ws := wsScan.2
    let deg0 := t_auto - 1
    if !checkNoPeel (2 * delta) n_max deg0 then false
    else
      let K_lay := ts.length - 1
      (List.range ts.length).all fun r =>
        let tr := ts.getD r 0
        let s_lo := 2 * tr
        if n_max < s_lo then true
        else
          let deg_top := if r = K_lay then yR else ts.getD (r + 1) 0 - 1
          let mb := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * ws.getD j W)) (1000 * deg0 + lam * W)
          let bad_below := (List.range r).foldl (fun acc j =>
            let prev := if j = 0 then W else ws.getD (j - 1) W
            acc + 6 * (prev - ws.getD j W)) 0
          let e1 := excOfF (getF m d1 (tr - 1) false) W1 (tr - 1)
          let e2 := excOfF (getF m d2 (tr - 1) false) W2 (tr - 1)
          let e3 := excOfF (getF m d3 (tr - 1) false) W3 (tr - 1)
          let tot_M0 := e1.1 + e2.1 + e3.1
          let tot_ex := 2 * (e1.2 + e2.2 + e3.2)
          let n_cap := if 0 < deg_top then deg_top + (aR * yR) / deg_top else n_max + 1
          let rawCuts := [s_lo, n_max, n_max + 1]
            ++ (if s_lo < 2 * deg_top ∧ 2 * deg_top ≤ n_max then [2 * deg_top] else [])
            ++ (if s_lo < n_cap ∧ n_cap ≤ n_max then [n_cap] else [])
          let cuts := sortDedupNat rawCuts
          (List.range (cuts.length - 1)).all fun ci =>
            let nlo := cuts.getD ci 0
            let nhi := cuts.getD (ci + 1) 0 - 1
            if nhi < nlo then true
            else
              let ePiece (n : ℕ) : ℕ :=
                if nhi ≤ 2 * deg_top then (n * n) / 4
                else if n_cap ≤ nlo then aR * yR
                else deg_top * (n - deg_top)
              let pieceOk (w_sl w_co : ℕ) : Bool :=
                [nlo, nhi].all fun n =>
                  let vh := 1000 * ePiece n + lam * (w_sl * n + w_co)
                  decide (vh < C * (n - 1)) &&
                  if n < n_max then
                    decide (vh + mb + lam * bad_below < C * n) &&
                    decide (vh + mb * (n_max - n) + lam * bad_below < C * (n_max - 1))
                  else true
              pieceOk W 0 || pieceOk tot_M0 tot_ex

private def runR3Aux (m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 : ℕ) : Bool :=
  (fuel.repeat (fun (ih : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) => fun C W W1 W2 W3 =>
    if C ≤ lam * W + 1000 then false
    else
      let u_min := C - lam * W
      let delta := u_min / 1000 + 1
      if yR < delta then true
      else
        let t_auto := max delta ((aR + 2) / 2)
        if checkTcoresR3 m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto then true
        else if delta < 2 then false
        else
          let wn1 := m0OfF (getF m d1 (delta - 1) false) W1
          let wn2 := m0OfF (getF m d2 (delta - 1) false) W2
          let wn3 := m0OfF (getF m d3 (delta - 1) false) W3
          let drop1 := W1 - wn1; let drop2 := W2 - wn2; let drop3 := W3 - wn3
          let bestDrop := max drop1 (max drop2 drop3)
          if bestDrop = 0 then false
          else
            let tup :=
              if bestDrop = drop1 then (wn1, W2, W3)
              else if bestDrop = drop2 then (W1, wn2, W3)
              else (W1, W2, wn3)
            let W1' := tup.1; let W2' := tup.2.1; let W3' := tup.2.2
            let W' := min W (W1' + W2' + W3')
            let e1 := epsAllpairsTop1 delta u_min aR yR
            if C ≤ e1 then false
            else ih (C - e1) W' W1' W2' W3')
    (fun _ _ _ _ _ => false)) C W W1 W2 W3

private def verifyR3Box (κ : ℕ → ℕ → ℕ → ℕ → ℕ) (m d1 d2 d3 eFixed W1 W2 W3 : ℕ) (wit : Option (Bool × ℕ)) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := m - 1 - d1 - d2 - d3
  let yR := m - 2 - d1 - d2 - d3
  let nR := aR + yR
  let E_R := aR * yR
  let kn := kneserWinCapR3 κ m d1 d2 d3 W1 W2 W3
  wit.elim
    (decide (eFixed + E_R + nR * (W1 + W2 + W3) < target) ||
     decide (eFixed + kn.2 + E_R + nR * kn.1 < target))
    fun w =>
      let useKn := w.1; let lam := w.2
      let Wcap := if useKn then kn.1 else W1 + W2 + W3
      let eF := if useKn then eFixed + kn.2 else eFixed
      if lam < 1000 ∨ target ≤ eF ∨ aR = 0 ∨ yR = 0 then false
      else
        let rhs := lam * (target - eF) - (lam - 1000) * E_R
        let c1 := if 1 < rhs then (rhs - 1) / nR else 0
        let c2 := if lam * Wcap + 1 < rhs then (rhs - lam * Wcap - 1) / (nR - 1) else 0
        let C := max c1 c2
        0 < C && runR3Aux m d1 d2 d3 aR yR lam 20 C Wcap W1 W2 W3

private def unpack (b v x y : ℕ) : ℕ :=
  (v >>> (6*((b+1)*x+y))) &&& 63

private def overlay (m₀ d₀ b v : ℕ) (rest : ℕ → ℕ → ℕ → ℕ → ℕ) (m d x y : ℕ) :=
  if m = m₀ ∧ d = d₀ ∧ x ≤ b ∧ y ≤ b then unpack b v x y else rest m d x y

private def agrees (m d b v : ℕ) : Bool :=
  (List.range (b+1)).all fun x =>
    (List.range (b+1)).all fun y => decide (unpack b v x y = kappaWin m d x y)

private theorem overlay_eq {m₀ d₀ b v : ℕ} (h : agrees m₀ d₀ b v = true) :
    overlay m₀ d₀ b v kappaWin = kappaWin := by
  funext m d x y
  unfold overlay
  split
  · next ht =>
      obtain ⟨rfl,rfl,hx,hy⟩ := ht
      unfold agrees at h
      have r := List.all_eq_true.mp h x (List.mem_range.mpr (Nat.lt_succ_of_le hx))
      exact of_decide_eq_true (List.all_eq_true.mp r y (List.mem_range.mpr (Nat.lt_succ_of_le hy)))
  · rfl

private def tab27_5 : ℕ :=
  22148762705189818806830925976507083567735056640501277855044813679224133911024674228590132382519633899542343951691210765752061197899461506161967104

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private theorem ok27_5 : agrees 27 5 8 tab27_5 = true := by decide +kernel

private def tab27_4 : ℕ :=
  25320062819796529982952502234584812410073365213654800522469599200128952301288747714743638051594392047273562940736915206098541827406548537704448000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private theorem ok27_4 : agrees 27 4 8 tab27_4 = true := by decide +kernel

private def tab27_3 : ℕ :=
  67235690981551462192440570400730277612820258092849679663756468059242548512011181841345654631424374057034322843139379040342504697179908165339539119168086226811818937431987012577450893607657200519701926008417083652571136

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private theorem ok27_3 : agrees 27 3 10 tab27_3 = true := by decide +kernel

private def tab27_2 : ℕ :=
  31207905722650078616105701432916705963406981508878414368889687503203911912767308368620342631298177620923652682616069428894109894782034703503590371532358455974157017771338376663282248289600318968396331938401515332652630793957193348686832437343564556046809694208

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private theorem ok27_2 : agrees 27 2 11 tab27_2 = true := by decide +kernel

private def tab27_1 : ℕ :=
  7021438593145746674905504292856974939062846532889133960982481744593319926210187558651797036778650541582491597784971231502289835665079517942469014941492403694709104387096548228156977236330596998366513537430494656854823804789610850508594378004187437495512637494906836915614534124617396240993021001029519836676995190040199128943010030645943524098505983133677696066174958305750713698805313592216232755462144000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private theorem ok27_1 : agrees 27 1 14 tab27_1 = true := by decide +kernel

private def fast := overlay 27 1 14 tab27_1 (overlay 27 2 11 tab27_2 (overlay 27 3 10 tab27_3 (overlay 27 4 8 tab27_4 (overlay 27 5 8 tab27_5 (kappaWin)))))

private theorem fast_eq : fast = kappaWin := by
  unfold fast
  rw [overlay_eq ok27_5, overlay_eq ok27_4, overlay_eq ok27_3, overlay_eq ok27_2, overlay_eq ok27_1]

private def base (κ : ℕ → ℕ → ℕ → ℕ → ℕ) (m i j k : ℕ) :=
  verifyR3Box κ m i j k
    (eCSharp m i + eCSharp m j + eCSharp m k +
      e12_21_35 m i j + e12_21_35 m i k + e12_21_35 m j k)
    (dCSharp m i) (dCSharp m j) (dCSharp m k)

private def coarse : ℕ → ℕ → ℕ → ℕ → Option (Bool × ℕ)
  | 27, 1, 1, 2 => some (true, 1000)
  | 27, 1, 1, 3 => some (true, 1000)
  | 27, 1, 1, 4 => some (true, 1000)
  | 27, 1, 1, 5 => some (true, 1000)
  | _, _, _, _ => none

private def weights (κ : ℕ → ℕ → ℕ → ℕ → ℕ) (m i j k x y z : ℕ) :=
  verifyR3Box κ m i j k
    (eC21_35 m i x + eC21_35 m j y + eC21_35 m k z +
      e12EdgeBound e12_21_35 m i j x y +
      e12EdgeBound e12_21_35 m i k x z +
      e12EdgeBound e12_21_35 m j k y z)
    x y z

-- The two-bit fields mean direct, plain multiplier, or window multiplier.
private def readCert (tab b c x y z : ℕ) : Option (Bool × ℕ) :=
  let n := (x * (b+1) + y) * (c+1) + z
  let tag := (tab >>> (2*n)) &&& 3
  if tag = 0 then none else some (tag == 2, 1000)

private def allCells (f : ℕ → ℕ → ℕ → Bool) (a b c : ℕ) : Bool :=
  (List.range (b+1)).all fun y => (List.range (c+1)).all fun z => f a y z

private theorem allCells_sound {f : ℕ → ℕ → ℕ → Bool} {x y z b c : ℕ}
    (h : allCells f x b c = true) (hy : y ≤ b) (hz : z ≤ c) : f x y z = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h y (List.mem_range.mpr (Nat.lt_succ_of_le hy)))
    z (List.mem_range.mpr (Nat.lt_succ_of_le hz))

-- Weights for m = 27, distances (1,1,1).
private def cert0 : ℕ := 4481678888687548123394390280459548110265001673986259447315286427815182445379404851183034880579458724077432886335518023310146536430888623844971256213493392760643989361263066260920669278649418337023575555754726450153846840005321123238441342062674706166284047492664968832142078451835269118608382901120987661536786951629517716120689155101802848436421357673707623175942653207059339516045431096973288959990726733604087404293662390049567120622986112472351542076814156561498358019064270545661110884713365929234318628116201139886292468925455518869613340811986174205940480678113847387466556920027395148191785812418261548957742035596777725052571300229397025594226091402489481608689634123263974778579057238778385629377131522132168512681444017435889260718730390212486082491714889122634802136904729918783253349040763996195751294475418639712056387509070401841257750927819287032998121404591913704417840261689013691772406142030856249709666500139746197981735080889442672556776178753110317094905038248417394752288046948572454972778856628202517170306338413713179878018417816439540262538678762873382427337885801500246734477440233820238984128179812712397573915410338460266205037881572425510498375513138494725457463375475598134167369588177361849388485989437030092394417646125362735528978139794678324276225061242351475986164856517620849557051772496123124356521995156057567872757986953203676291346469284371549759599380521769461232146755669882592934123479043818648199972172448068198577735319422085346053027075131089959187239659375548082843024664022956774401481107131278035007547088795124468306912201703584811409723366052161843723662096991000795465739002484677863455711117702970102466764944032243578632864086171877213560362207773984830575441930093518626853088402265017453107031231171054666943785130814302249941383461844449149507958406001187888975729536471377862844653390574121876181624142821890752435920050807562390882186556435004456732019120410623723837222007568637255772607523746519417875422014961103152397282926082540807432543372529361373144399401541697536

private def cell0 (x y z : ℕ) : Bool :=
  if (1 = 1 → x ≤ y) ∧ (1 = 1 → y ≤ z) then
    weights fast 27 1 1 1 x y z (readCert cert0 14 14 x y z)
  else true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_0 : allCells cell0 0 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_1 : allCells cell0 1 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_2 : allCells cell0 2 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_3 : allCells cell0 3 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_4 : allCells cell0 4 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_5 : allCells cell0 5 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_6 : allCells cell0 6 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_7 : allCells cell0 7 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_8 : allCells cell0 8 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_9 : allCells cell0 9 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_10 : allCells cell0 10 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_11 : allCells cell0 11 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_12 : allCells cell0 12 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_13 : allCells cell0 13 14 14 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_14 : allCells cell0 14 14 14 = true := by decide +kernel

private theorem cell0_ok (x y z : ℕ) (hx : x ≤ 14) (hy : y ≤ 14) (hz : z ≤ 14)
    (hxy : 1 = 1 → x ≤ y) (hyz : 1 = 1 → y ≤ z) :
    weights kappaWin 27 1 1 1 x y z (readCert cert0 14 14 x y z) = true := by
  have he : allCells cell0 x 14 14 = true := by
    interval_cases x
    · exact cell0_0
    · exact cell0_1
    · exact cell0_2
    · exact cell0_3
    · exact cell0_4
    · exact cell0_5
    · exact cell0_6
    · exact cell0_7
    · exact cell0_8
    · exact cell0_9
    · exact cell0_10
    · exact cell0_11
    · exact cell0_12
    · exact cell0_13
    · exact cell0_14
  have h := allCells_sound he hy hz
  unfold cell0 at h
  rw [if_pos ⟨hxy,hyz⟩,fast_eq] at h
  exact h

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band27_1 (j k : ℕ) (lo : 1 ≤ j) (hj : j ≤ k) (hs : 1+j+k ≤ 27-2) (ex1_1 : ¬(j = 1 ∧ k = 1)) :
    base fast 27 1 j k (coarse 27 1 j k) = true := by
  have h2 : j ≤ 12 := by omega
  have h3 : k ≤ 24 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> (first | decide +kernel | omega))

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band27_2 (j k : ℕ) (lo : 2 ≤ j) (hj : j ≤ k) (hs : 2+j+k ≤ 27-2) :
    base fast 27 2 j k (coarse 27 2 j k) = true := by
  have h2 : j ≤ 11 := by omega
  have h3 : k ≤ 23 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band27_3 (j k : ℕ) (lo : 3 ≤ j) (hj : j ≤ k) (hs : 3+j+k ≤ 27-2) :
    base fast 27 3 j k (coarse 27 3 j k) = true := by
  have h2 : j ≤ 11 := by omega
  have h3 : k ≤ 22 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band27_4 (j k : ℕ) (lo : 4 ≤ j) (hj : j ≤ k) (hs : 4+j+k ≤ 27-2) :
    base fast 27 4 j k (coarse 27 4 j k) = true := by
  have h2 : j ≤ 10 := by omega
  have h3 : k ≤ 21 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band27_5 (j k : ℕ) (lo : 5 ≤ j) (hj : j ≤ k) (hs : 5+j+k ≤ 27-2) :
    base fast 27 5 j k (coarse 27 5 j k) = true := by
  have h2 : j ≤ 10 := by omega
  have h3 : k ≤ 20 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band27_6 (j k : ℕ) (lo : 6 ≤ j) (hj : j ≤ k) (hs : 6+j+k ≤ 27-2) :
    base fast 27 6 j k (coarse 27 6 j k) = true := by
  have h2 : j ≤ 9 := by omega
  have h3 : k ≤ 19 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band27_7 (j k : ℕ) (lo : 7 ≤ j) (hj : j ≤ k) (hs : 7+j+k ≤ 27-2) :
    base fast 27 7 j k (coarse 27 7 j k) = true := by
  have h2 : j ≤ 9 := by omega
  have h3 : k ≤ 18 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem completeBand (m : ℕ) (lm : 27 ≤ m) (hm : m ≤ 27)
    (d₁ d₂ d₃ : ℕ) (ld : 1 ≤ d₁) (hd : d₁ ≤ 7) (h12 : d₁ ≤ d₂) (h23 : d₂ ≤ d₃)
    (hsum : d₁+d₂+d₃ ≤ m-2)
    (e0 : ¬(m = 27 ∧ d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 1)) :
    base kappaWin m d₁ d₂ d₃ (coarse m d₁ d₂ d₃) = true := by
  rw [← fast_eq]
  interval_cases m
  · interval_cases d₁
    · exact band27_1 d₂ d₃ h12 h23 hsum (fun h => e0 ⟨rfl,rfl,h.1,h.2⟩)
    · exact band27_2 d₂ d₃ h12 h23 hsum
    · exact band27_3 d₂ d₃ h12 h23 hsum
    · exact band27_4 d₂ d₃ h12 h23 hsum
    · exact band27_5 d₂ d₃ h12 h23 hsum
    · exact band27_6 d₂ d₃ h12 h23 hsum
    · exact band27_7 d₂ d₃ h12 h23 hsum

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
theorem result : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro m lm hm d₁ d₂ d₃ ld hd h12 h23 hsum
  by_cases e0 : m = 27 ∧ d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 1
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := e0
    right
    intro x y z hx hy hz hxy hyz
    exact ⟨readCert cert0 14 14 x y z, cell0_ok x y z hx hy hz hxy hyz⟩
  left
  exact ⟨coarse m d₁ d₂ d₃, completeBand m lm hm d₁ d₂ d₃ ld hd h12 h23 hsum e0⟩

end OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3.result
