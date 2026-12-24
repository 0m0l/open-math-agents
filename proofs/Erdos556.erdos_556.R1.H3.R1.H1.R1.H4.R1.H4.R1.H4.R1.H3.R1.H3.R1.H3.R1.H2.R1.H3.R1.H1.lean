import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Arithmetic adapted from the imported OMA reduction (Apache-2.0).
-- The window minimum is a parameter so the checked cache can be substituted.
-- The idea of packing the window values into six-bit fields is due to
-- @jmillertasirio, open-math-agents PR #352868.
namespace OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1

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

private def tab29_4 : ℕ :=
  657607783528884998402635616788354016200478333482361348065741168600011916080035766754069111751569925182454888832235222046981958678554806617980989489330981646192754010283234935439360

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private theorem ok29_4 : agrees 29 4 9 tab29_4 = true := by decide +kernel

private def tab29_3 : ℕ :=
  67235690981551462192441738385528388894796230232780738938335640725740404143353410114630247936545955961704706670475812859755661775359460508774111337394817357409177712615777021361907502676606226312372992838497614679769088

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private theorem ok29_3 : agrees 29 3 10 tab29_3 = true := by decide +kernel

private def tab29_2 : ℕ :=
  50114616840056431569693583047437521167508147268912756158659032784104357462240644551484233743941338031949661503226922262862640229435276130299072974945639236618918986327686994001027085385136808528320225659711227784060373575950551830405120845656359288842503786601917085294151571879721087884080077146391838720

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private theorem ok29_2 : agrees 29 2 12 tab29_2 = true := by decide +kernel

private def tab29_1 : ℕ :=
  8581567765294605265930380585856922233485030883789594105401107447468516006715398897650377378748871554206701748742522919114631593121309909247902086614477329510180454156838045787188298510857642003315420379010812220065106620307149284176088734123558593528139342496735521894327077230765505562901150939323399688905354722162873775924250576850321802119356205341852277152038924308141921171082504596269857404616704000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private theorem ok29_1 : agrees 29 1 14 tab29_1 = true := by decide +kernel

private def fast := overlay 29 1 14 tab29_1 (overlay 29 2 12 tab29_2 (overlay 29 3 10 tab29_3 (overlay 29 4 9 tab29_4 (kappaWin))))

private theorem fast_eq : fast = kappaWin := by
  unfold fast
  rw [overlay_eq ok29_4, overlay_eq ok29_3, overlay_eq ok29_2, overlay_eq ok29_1]

private def base (κ : ℕ → ℕ → ℕ → ℕ → ℕ) (m i j k : ℕ) :=
  verifyR3Box κ m i j k
    (eCSharp m i + eCSharp m j + eCSharp m k +
      e12_21_35 m i j + e12_21_35 m i k + e12_21_35 m j k)
    (dCSharp m i) (dCSharp m j) (dCSharp m k)

private def coarse : ℕ → ℕ → ℕ → ℕ → Option (Bool × ℕ)
  | 29, 1, 1, 1 => some (true, 1000)
  | 29, 1, 1, 3 => some (true, 1000)
  | 29, 1, 1, 4 => some (true, 1000)
  | 29, 1, 2, 2 => some (true, 1000)
  | 29, 1, 2, 3 => some (false, 1000)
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

-- Weights for m = 29, distances (1,1,2).
private def cert0 : ℕ := 706590754528518751562872002347338338192615152752585145596504293439515963514296673594805335535946411711010170631366606123975847834245546764724420261573645140530074247558433065732510607490328252106775330160666602966924709738369433801660539630633588650928104018684677720373408655906257401272229649039238688504785462613227763595296356224707333212380027458234277903528889140073615707755298520232956396339820909882501736716162340406894680079863684269776831920221139755645559584736465281563580029622453756648302096736851420621609839082759815384751522211670501085532257498620655457172390477644351850631684145629456596288129387073830191948651671351404678071206703610761846305993257996663271262982297374272681017782188220940816171059802241261072017300553326645891486012480829126015029592853445442075112348531525202622106468346623833911281722923644686938808157283565517927430518428636983464807890686840592879556392421769286730688119189967743866051466878482909127544511683516205488623023716826972951345986059111579887033656249588388186398217545669334076302591522288956759041984773471278560578679579889599754654300314333373014081178218708553138441225311308923881428919322284378586877591123733260406622733999534482591313496547378944603561167278361595739246937193152332296730452721649021367781045322264005254512666931827285359878525967409974979162989723126355799277007783398853925910587222032587625625460062910648844640218785775167370924157753867324929172999796368305363419807594866689818012913965066846930779689183001795790889325059307691216396943751052927943256709655611526986945617093385179180958573285471964759883459414240149491661298069201187914257101613072370259628448756457668329674710077957072988524243260382992052399226246096999664155364566779795851975625724267593728

private def cell0 (x y z : ℕ) : Bool :=
  if (1 = 1 → x ≤ y) ∧ (1 = 2 → y ≤ z) then
    weights fast 29 1 1 2 x y z (readCert cert0 14 12 x y z)
  else true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_0 : allCells cell0 0 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_1 : allCells cell0 1 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_2 : allCells cell0 2 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_3 : allCells cell0 3 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_4 : allCells cell0 4 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_5 : allCells cell0 5 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_6 : allCells cell0 6 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_7 : allCells cell0 7 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_8 : allCells cell0 8 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_9 : allCells cell0 9 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_10 : allCells cell0 10 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_11 : allCells cell0 11 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_12 : allCells cell0 12 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_13 : allCells cell0 13 14 12 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem cell0_14 : allCells cell0 14 14 12 = true := by decide +kernel

private theorem cell0_ok (x y z : ℕ) (hx : x ≤ 14) (hy : y ≤ 14) (hz : z ≤ 12)
    (hxy : 1 = 1 → x ≤ y) (hyz : 1 = 2 → y ≤ z) :
    weights kappaWin 29 1 1 2 x y z (readCert cert0 14 12 x y z) = true := by
  have he : allCells cell0 x 14 12 = true := by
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
private theorem band29_1 (j k : ℕ) (lo : 1 ≤ j) (hj : j ≤ k) (hs : 1+j+k ≤ 29-2) (ex1_2 : ¬(j = 1 ∧ k = 2)) :
    base fast 29 1 j k (coarse 29 1 j k) = true := by
  have h2 : j ≤ 13 := by omega
  have h3 : k ≤ 26 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> (first | decide +kernel | omega))

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band29_2 (j k : ℕ) (lo : 2 ≤ j) (hj : j ≤ k) (hs : 2+j+k ≤ 29-2) :
    base fast 29 2 j k (coarse 29 2 j k) = true := by
  have h2 : j ≤ 12 := by omega
  have h3 : k ≤ 25 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band29_3 (j k : ℕ) (lo : 3 ≤ j) (hj : j ≤ k) (hs : 3+j+k ≤ 29-2) :
    base fast 29 3 j k (coarse 29 3 j k) = true := by
  have h2 : j ≤ 12 := by omega
  have h3 : k ≤ 24 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band29_4 (j k : ℕ) (lo : 4 ≤ j) (hj : j ≤ k) (hs : 4+j+k ≤ 29-2) :
    base fast 29 4 j k (coarse 29 4 j k) = true := by
  have h2 : j ≤ 11 := by omega
  have h3 : k ≤ 23 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band29_5 (j k : ℕ) (lo : 5 ≤ j) (hj : j ≤ k) (hs : 5+j+k ≤ 29-2) :
    base fast 29 5 j k (coarse 29 5 j k) = true := by
  have h2 : j ≤ 11 := by omega
  have h3 : k ≤ 22 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band29_6 (j k : ℕ) (lo : 6 ≤ j) (hj : j ≤ k) (hs : 6+j+k ≤ 29-2) :
    base fast 29 6 j k (coarse 29 6 j k) = true := by
  have h2 : j ≤ 10 := by omega
  have h3 : k ≤ 21 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem band29_7 (j k : ℕ) (lo : 7 ≤ j) (hj : j ≤ k) (hs : 7+j+k ≤ 29-2) :
    base fast 29 7 j k (coarse 29 7 j k) = true := by
  have h2 : j ≤ 10 := by omega
  have h3 : k ≤ 20 - j := by omega
  interval_cases j <;>
    (norm_num at h3
     interval_cases k <;> decide +kernel)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
private theorem completeBand (m : ℕ) (lm : 29 ≤ m) (hm : m ≤ 29)
    (d₁ d₂ d₃ : ℕ) (ld : 1 ≤ d₁) (hd : d₁ ≤ 7) (h12 : d₁ ≤ d₂) (h23 : d₂ ≤ d₃)
    (hsum : d₁+d₂+d₃ ≤ m-2)
    (e0 : ¬(m = 29 ∧ d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 2)) :
    base kappaWin m d₁ d₂ d₃ (coarse m d₁ d₂ d₃) = true := by
  rw [← fast_eq]
  interval_cases m
  · interval_cases d₁
    · exact band29_1 d₂ d₃ h12 h23 hsum (fun h => e0 ⟨rfl,rfl,h.1,h.2⟩)
    · exact band29_2 d₂ d₃ h12 h23 hsum
    · exact band29_3 d₂ d₃ h12 h23 hsum
    · exact band29_4 d₂ d₃ h12 h23 hsum
    · exact band29_5 d₂ d₃ h12 h23 hsum
    · exact band29_6 d₂ d₃ h12 h23 hsum
    · exact band29_7 d₂ d₃ h12 h23 hsum

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 32768 in
theorem result : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro m lm hm d₁ d₂ d₃ ld hd h12 h23 hsum
  by_cases e0 : m = 29 ∧ d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 2
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := e0
    right
    intro x y z hx hy hz hxy hyz
    exact ⟨readCert cert0 14 12 x y z, cell0_ok x y z hx hy hz hxy hyz⟩
  left
  exact ⟨coarse m d₁ d₂ d₃, completeBand m lm hm d₁ d₂ d₃ ld hd h12 h23 hsum e0⟩

end OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1.result
