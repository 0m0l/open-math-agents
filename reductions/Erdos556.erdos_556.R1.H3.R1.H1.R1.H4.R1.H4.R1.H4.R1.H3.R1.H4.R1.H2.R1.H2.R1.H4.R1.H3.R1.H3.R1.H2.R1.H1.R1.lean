import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1`

Clean 3-way low-RAM split of `R2Micro_11` `(d1, d2) = (1, 1)` (`H4.R1.H3.R1.H3.R1.H2.R1.H1`):
* `H1`: `W1 ≤ 3 ∧ ¬ (W1 = 3 ∧ W2 = 4)` (4 boxes: `(2,5),(2,6),(3,5),(3,6)`).
* `H2`: `(W1 = 3 ∧ W2 = 4) ∨ W1 = 4` (4 boxes: `(3,4),(4,4),(4,5),(4,6)`).
* `H3`: `5 ≤ W1` (3 boxes: `(5,5),(5,6),(6,6)`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1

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

private def e12_10_11 (m d1 d2 : ℕ) : ℕ :=
  if m = 10 ∧ d1 = 1 ∧ d2 = 2 then 56
  else if m = 10 ∧ d1 = 1 ∧ d2 = 3 then 60
  else if m = 10 ∧ d1 = 1 ∧ d2 = 4 then 72
  else if m = 10 ∧ d1 = 2 ∧ d2 = 2 then 46
  else if m = 10 ∧ d1 = 2 ∧ d2 = 3 then 54
  else if m = 10 ∧ d1 = 3 ∧ d2 = 3 then 34
  else if m = 11 ∧ d1 = 1 ∧ d2 = 1 then 60
  else if m = 11 ∧ d1 = 1 ∧ d2 = 2 then 60
  else if m = 11 ∧ d1 = 1 ∧ d2 = 3 then 66
  else if m = 11 ∧ d1 = 1 ∧ d2 = 4 then 72
  else if m = 11 ∧ d1 = 1 ∧ d2 = 5 then 96
  else if m = 11 ∧ d1 = 2 ∧ d2 = 2 then 52
  else if m = 11 ∧ d1 = 2 ∧ d2 = 3 then 58
  else if m = 11 ∧ d1 = 3 ∧ d2 = 3 then 34
  else eC1C2Base m d1 d2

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

private def diffFullWinMask (L maxA sm tm : ℕ) : ℕ :=
  (List.range maxA).foldl (fun acc r =>
    if r < L then
      let hit := (List.range L).any fun s =>
        ((sm >>> s) &&& 1 == 1) &&
        (((tm >>> ((s + L - r) % L)) &&& 1 == 1) || ((tm >>> ((s + r) % L)) &&& 1 == 1))
      if hit then acc ||| (1 <<< r) else acc
    else acc) 0

private def exactKneserFullForb (m d1 d2 p1 q1 p2 q2 : ℕ) : Bool :=
  if p1 = 0 ∨ q1 = 0 ∨ p2 = 0 ∨ q2 = 0 then false
  else
    let L1 := m + d1
    let L2 := m + d2
    let maxA := m + d1 - 1
    let df1 := (List.range (1 <<< L1)).filter (fun mk => isDfreeMask L1 d1 mk)
    let df2 := (List.range (1 <<< L2)).filter (fun mk => isDfreeMask L2 d2 mk)
    let s1s := df1.filter fun mk => popcntL L1 mk == p1 && (mk &&& 1 == 1)
    let t1s := df1.filter fun mk => popcntL L1 mk == q1
    let s2s := df2.filter fun mk => popcntL L2 mk == p2 && (mk &&& 1 == 1)
    let t2s := df2.filter fun mk => popcntL L2 mk == q2
    let w1s := (s1s.flatMap fun sm => t1s.map fun tm => diffFullWinMask L1 maxA sm tm).eraseDups
    let w2s := (s2s.flatMap fun sm => t2s.map fun tm => diffFullWinMask L2 maxA sm tm).eraseDups
    w1s.all fun m1 =>
      w2s.all fun m2 =>
        (List.range d1).any fun dh =>
          let h := m + dh
          (List.range (h - 1)).any fun r1 =>
            let r2 := h - r1 - 2
            (((m1 >>> r1) &&& 1) == 1) && (((m2 >>> r2) &&& 1) == 1)

private def isMicroR2_10_11 (m d1 d2 : ℕ) : Bool :=
  (m == 10 && ((d1 == 1 && (d2 == 1 || d2 == 2 || d2 == 3 || d2 == 4)) ||
               (d1 == 2 && (d2 == 2 || d2 == 3)))) ||
  (m == 11 && ((d1 == 1 && (d2 == 1 || d2 == 2 || d2 == 3 || d2 == 4)) ||
               (d1 == 2 && d2 == 2)))

private def R2MicroForM (m_target : ℕ) : Prop :=
  Top2CoreEngine → BipGHLM → JacksonVZ →
    ∀ d1 d2 : ℕ, 1 ≤ d1 → d1 ≤ 7 → d1 ≤ d2 → d1 + d2 ≤ 2 * m_target - 2 → isMicroR2_10_11 m_target d1 d2 = true →
    ∀ W1 W2 : ℕ, W1 ≤ dCSharp m_target d1 → W2 ≤ dCSharp m_target d2 → (d1 = d2 → W1 ≤ W2) →
    (∃ (R : SimpleGraph (Fin (2 * m_target - 1 - d1 - d2) ⊕ Fin (2 * m_target - 2 - d1 - d2)))
       (w1 w2 : Fin (2 * m_target - 1 - d1 - d2) ⊕ Fin (2 * m_target - 2 - d1 - d2) → ℕ),
      (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (∀ k : ℕ, m_target ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
      (∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2) ∧
      (4 * m_target - 1) * (4 * m_target - 2) ≤ 3 * (eC10_11 m_target d1 W1 + eC10_11 m_target d2 W2 +
        e12EdgeBound e12_10_11 m_target d1 d2 W1 W2 +
        (Finset.univ.filter fun p : Fin (2 * m_target - 1 - d1 - d2) × Fin (2 * m_target - 2 - d1 - d2) =>
          R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) ∧
      (∀ x y, x ≠ y → x.isLeft = y.isLeft →
        (∀ forb : ℕ → Bool,
          (∀ r : ℕ, r < m_target + d1 → forb r = true →
            ∃ h : ℕ, m_target ≤ h ∧ h < m_target + d1 ∧
              ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m_target + d1 - r) + 1 = h) ∧
                ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
          w1 y ≤ exactMaxT (m_target + d1) d1 forb (w1 x)) ∧
        (∀ forb : ℕ → Bool,
          (∀ r : ℕ, r < m_target + d2 → forb r = true →
            ∃ h : ℕ, m_target ≤ h ∧ h < m_target + d2 ∧
              ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m_target + d2 - r) + 1 = h) ∧
                ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
          w2 y ≤ exactMaxT (m_target + d2) d2 forb (w2 x))) ∧
      (∀ x y, x.isLeft → y.isRight →
        (∀ forb : ℕ → Bool,
          (∀ r : ℕ, r < m_target + d1 → forb r = true →
            ∃ h : ℕ, m_target ≤ h ∧ h < m_target + d1 ∧
              ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m_target + d1 - r) = h)) ∧
                ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
          w1 y ≤ exactMaxT (m_target + d1) d1 forb (w1 x) ∧
          w1 x ≤ exactMaxT (m_target + d1) d1 (fun r => forb ((m_target + d1 - r) % (m_target + d1))) (w1 y)) ∧
        (∀ forb : ℕ → Bool,
          (∀ r : ℕ, r < m_target + d2 → forb r = true →
            ∃ h : ℕ, m_target ≤ h ∧ h < m_target + d2 ∧
              ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m_target + d2 - r) = h)) ∧
                ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
          w2 y ≤ exactMaxT (m_target + d2) d2 forb (w2 x) ∧
          w2 x ≤ exactMaxT (m_target + d2) d2 (fun r => forb ((m_target + d2 - r) % (m_target + d2))) (w2 y))) ∧
      (∀ x y, x ≠ y → x.isLeft = y.isLeft →
        exactKneserFullForb m_target d1 d2 (w1 x) (w1 y) (w2 x) (w2 y) = false) ∧
      (m_target = 11 → d1 = 1 → d2 = 1 →
        ∃ eC1 eC2 : ℕ, eC1 ≤ eC10_11 11 1 W1 ∧ eC2 ≤ eC10_11 11 1 W2 ∧
          (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC1 + eC2 + e12EdgeBound e12_10_11 11 1 1 W1 W2 +
            (Finset.univ.filter fun p : Fin (2 * m_target - 1 - d1 - d2) × Fin (2 * m_target - 2 - d1 - d2) =>
              R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) ∧
          ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w1 x ∧ 4 ≤ w1 y ∧
            (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
            (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC1 ≤ 28) ∧
          ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w2 x ∧ 4 ≤ w2 y ∧
            (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
            (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC2 ≤ 28))) →
    False

private def R2Micro11D1Slice (PW : ℕ → ℕ → Prop) : Prop :=
  Top2CoreEngine → BipGHLM → JacksonVZ →
    ∀ (d1 d2 : ℕ), 1 ≤ d1 → d1 ≤ 7 → d1 ≤ d2 → d1 + d2 ≤ 2 * 11 - 2 →
      isMicroR2_10_11 11 d1 d2 = true → (d1 = 1 ∧ d2 = 1) →
      ∀ (W1 W2 : ℕ), W1 ≤ dCSharp 11 d1 → W2 ≤ dCSharp 11 d2 → (d1 = d2 → W1 ≤ W2) → PW W1 W2 →
      ¬ (∃ (R : SimpleGraph (Fin (2 * 11 - 1 - d1 - d2) ⊕ Fin (2 * 11 - 2 - d1 - d2)))
           (w1 w2 : Fin (2 * 11 - 1 - d1 - d2) ⊕ Fin (2 * 11 - 2 - d1 - d2) → ℕ),
        (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
        (∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
        (∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2) ∧
        (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC10_11 11 d1 W1 + eC10_11 11 d2 W2 +
          e12EdgeBound e12_10_11 11 d1 d2 W1 W2 +
          (Finset.univ.filter fun p : Fin (2 * 11 - 1 - d1 - d2) × Fin (2 * 11 - 2 - d1 - d2) =>
            R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) ∧
        (∀ x y, x ≠ y → x.isLeft = y.isLeft →
          (∀ forb : ℕ → Bool,
            (∀ r : ℕ, r < 11 + d1 → forb r = true →
              ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d1 ∧
                ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (11 + d1 - r) + 1 = h) ∧
                  ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
            w1 y ≤ exactMaxT (11 + d1) d1 forb (w1 x)) ∧
          (∀ forb : ℕ → Bool,
            (∀ r : ℕ, r < 11 + d2 → forb r = true →
              ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d2 ∧
                ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (11 + d2 - r) + 1 = h) ∧
                  ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
            w2 y ≤ exactMaxT (11 + d2) d2 forb (w2 x))) ∧
        (∀ x y, x.isLeft → y.isRight →
          (∀ forb : ℕ → Bool,
            (∀ r : ℕ, r < 11 + d1 → forb r = true →
              ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d1 ∧
                ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (11 + d1 - r) = h)) ∧
                  ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
            w1 y ≤ exactMaxT (11 + d1) d1 forb (w1 x) ∧
            w1 x ≤ exactMaxT (11 + d1) d1 (fun r => forb ((11 + d1 - r) % (11 + d1))) (w1 y)) ∧
          (∀ forb : ℕ → Bool,
            (∀ r : ℕ, r < 11 + d2 → forb r = true →
              ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d2 ∧
                ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (11 + d2 - r) = h)) ∧
                  ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
            w2 y ≤ exactMaxT (11 + d2) d2 forb (w2 x) ∧
            w2 x ≤ exactMaxT (11 + d2) d2 (fun r => forb ((11 + d2 - r) % (11 + d2))) (w2 y))) ∧
        (∀ x y, x ≠ y → x.isLeft = y.isLeft →
          exactKneserFullForb 11 d1 d2 (w1 x) (w1 y) (w2 x) (w2 y) = false) ∧
        (11 = 11 → d1 = 1 → d2 = 1 →
          ∃ eC1 eC2 : ℕ, eC1 ≤ eC10_11 11 1 W1 ∧ eC2 ≤ eC10_11 11 1 W2 ∧
            (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC1 + eC2 + e12EdgeBound e12_10_11 11 1 1 W1 W2 +
              (Finset.univ.filter fun p : Fin (2 * 11 - 1 - d1 - d2) × Fin (2 * 11 - 2 - d1 - d2) =>
                R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) ∧
            ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w1 x ∧ 4 ≤ w1 y ∧
              (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
              (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC1 ≤ 28) ∧
            ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w2 x ∧ 4 ≤ w2 y ∧
              (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
              (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC2 ≤ 28)))

/-- `H1`: `R2Micro_11` `(1,1)` for `W1 ≤ 3 ∧ ¬ (W1 = 3 ∧ W2 = 4)`. -/
def H1 : Prop := R2Micro11D1Slice (fun W1 W2 => W1 ≤ 3 ∧ ¬ (W1 = 3 ∧ W2 = 4))

/-- `H2`: `R2Micro_11` `(1,1)` for `(W1 = 3 ∧ W2 = 4) ∨ W1 = 4`. -/
def H2 : Prop := R2Micro11D1Slice (fun W1 W2 => (W1 = 3 ∧ W2 = 4) ∨ W1 = 4)

/-- `H3`: `R2Micro_11` `(1,1)` for `5 ≤ W1`. -/
def H3 : Prop := R2Micro11D1Slice (fun W1 _ => 5 ≤ W1)

set_option maxRecDepth 4000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 hT2 hGHLM hJVZ d1 d2 hd1 hd7 hd12 hdhi hmic hP W1 W2 hW1 hW2 hord hR
  by_cases hc1 : W1 ≤ 3 ∧ ¬ (W1 = 3 ∧ W2 = 4)
  · exact h1 hT2 hGHLM hJVZ d1 d2 hd1 hd7 hd12 hdhi hmic hP W1 W2 hW1 hW2 hord hc1 hR
  · by_cases hc2 : (W1 = 3 ∧ W2 = 4) ∨ W1 = 4
    · exact h2 hT2 hGHLM hJVZ d1 d2 hd1 hd7 hd12 hdhi hmic hP W1 W2 hW1 hW2 hord hc2 hR
    · exact h3 hT2 hGHLM hJVZ d1 d2 hd1 hd7 hd12 hdhi hmic hP W1 W2 hW1 hW2 hord (by omega) hR

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
