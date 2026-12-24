import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1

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

private def FiniteEngines : Prop :=
  (∀ (L d : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (∀ k : ℕ, 2 * d + 3 ≤ k → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (d + 3) * (S.card + T.card) ≤ 2 * (L + 2 * d + 3 - k)) ∧
      (∀ k : ℕ, d + 2 ≤ k → k ≤ 2 * d + 2 → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (k - d) * S.card + (d + 3) * T.card ≤ 2 * L) ∧
      (d = 1 → (3 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → 5 * (S.card + T.card) ≤ 4 * L) ∧
      (d = 2 → (3 : ZMod L) ∉ D → (4 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → (-(4 : ZMod L)) ∉ D →
        3 * (S.card + T.card) ≤ 2 * L)) ∧
  (∀ (m : ℕ) (_hm : 6 ≤ m),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      2 * (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2)) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → D ≤ u_min → 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi1 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        phi1 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card)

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

private def Top1PeelAndKonig : Prop :=
  -- (1) Exact non-strict Top-1 Core (`F1-Exact`: `phi1 <= D * e` -> 2-connected core with strict `u_min < D * deg`)
  (∀ (D a b u_min : ℕ), 1 ≤ D → D < u_min → 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi1 (Finset.univ : Finset (Fin a ⊕ Fin b)) u ≤ D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        phi1 K u ≤ D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  -- (2) Exact Integer-Floor Peeling (`F14-Exact`)
  (∀ (a b W0 p T0 : ℕ), 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ w : Fin a ⊕ Fin b → ℕ, (∀ v, w v ≤ W0) →
      T0 ≤ bipEdgesIn G Finset.univ + ∑ v : Fin a ⊕ Fin b, w v →
      (a + b - 2) * p + min p (1 + W0) + W0 < T0 →
      ∃ S : Finset (Fin a ⊕ Fin b), 2 ≤ S.card ∧
        T0 ≤ bipEdgesIn G S + (∑ v ∈ S, w v) + p * (a + b - S.card) ∧
        ∀ v ∈ S, p + 1 ≤ (S.filter (G.Adj v)).card + w v) ∧
  -- (3) Bipartite Konig Matching / Vertex-Cover Theorem
  (∀ (a b : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    ∃ (CA : Finset (Fin a)) (CY : Finset (Fin b)) (M : Finset (Fin a × Fin b)),
      (∀ e ∈ M, G.Adj (Sum.inl e.1) (Sum.inr e.2)) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2) ∧
      (∀ x : Fin a, ∀ y : Fin b, G.Adj (Sum.inl x) (Sum.inr y) → x ∈ CA ∨ y ∈ CY) ∧
      CA.card + CY.card = M.card) ∧
  -- (4) Iterative Degree Peeling for Case-I layers
  (∀ (a b t : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    1 ≤ t →
    ∃ S : Finset (Fin a ⊕ Fin b),
      (∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) ∧
      bipEdgesIn G Finset.univ ≤ bipEdgesIn G S + (t - 1) * (a + b - S.card))

/- ### Auxiliary Computable Functions for Micro-Cycle Engines (`H1`, `H2`) -/

private def isDfreeMask (L d mask : ℕ) : Bool :=
  (List.range L).all fun x =>
    if (mask >>> x) &&& 1 == 1 then
      (List.range d).all fun j =>
        let t := j + 2
        ((mask >>> ((x + t) % L)) &&& 1) == 0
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
        if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    let bestT := allDfree.foldl (fun b tm =>
      if (tm &&& allowedT) == tm then max b (popcntL L tm) else b) 0
    max best bestT) 0

private def diffWinMask (L m sm tm : ℕ) : ℕ :=
  (List.range (m - 3)).foldl (fun acc j =>
    let r := j + 1
    let hit := (List.range L).any fun s =>
      ((sm >>> s) &&& 1 == 1) && ((tm >>> ((s + L - r) % L)) &&& 1 == 1)
    if hit then acc ||| (1 <<< j) else acc) 0

private def exactKneserR2Forb (m d1 d2 p1 q1 p2 q2 : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let df1 := (List.range (1 <<< L1)).filter (fun mk => isDfreeMask L1 d1 mk)
  let df2 := (List.range (1 <<< L2)).filter (fun mk => isDfreeMask L2 d2 mk)
  let s1s := df1.filter fun mk => popcntL L1 mk == p1 && (p1 == 0 || (mk &&& 1 == 1))
  let t1s := df1.filter fun mk => popcntL L1 mk == q1
  let s2s := df2.filter fun mk => popcntL L2 mk == p2 && (p2 == 0 || (mk &&& 1 == 1))
  let t2s := df2.filter fun mk => popcntL L2 mk == q2
  let w1s := (s1s.flatMap fun sm => t1s.map fun tm => diffWinMask L1 m sm tm).eraseDups
  let w2s := (s2s.flatMap fun sm => t2s.map fun tm => diffWinMask L2 m sm tm).eraseDups
  w1s.all fun m1 =>
    w2s.all fun m2 =>
      (List.range (m - 3)).any fun j =>
        let r := j + 1
        let r2 := m - 2 - r
        ((m1 >>> j) &&& 1 == 1) && (1 ≤ r2) && (r2 ≤ m - 3) && ((m2 >>> (r2 - 1)) &&& 1 == 1)

private def singleVertexCKVal (m d W0 : ℕ) : ℕ :=
  match m, d, W0 with
  | 6, 1, 2 => 20
  | 6, 1, 3 => 19
  | 6, 2, 2 => 20
  | 7, 1, 2 => 24
  | 7, 1, 3 => 24
  | 7, 1, 4 => 24
  | 7, 2, 2 => 27
  | 7, 2, 3 => 23
  | 8, 1, 2 => 37
  | 8, 1, 3 => 30
  | 8, 1, 4 => 28
  | 8, 2, 2 => 35
  | 8, 2, 3 => 28
  | 8, 2, 4 => 28
  | 9, 1, 2 => 44
  | 9, 1, 3 => 36
  | 9, 1, 4 => 34
  | 9, 2, 2 => 41
  | 9, 2, 3 => 32
  | 9, 2, 4 => 32
  | _, _, _ => eCSharp m d

private def edgeCKVal (m wA wY : ℕ) : ℕ :=
  let lo := min wA wY
  let hi := max wA wY
  match m, lo, hi with
  | 5, 2, 2 => 14
  | 6, 1, 3 => 16
  | 6, 2, 3 => 0
  | 6, 3, 3 => 0
  | 7, 1, 3 => 21
  | 7, 2, 3 => 20
  | 7, 3, 3 => 19
  | 7, 1, 4 => 20
  | 7, 2, 4 => 20
  | 7, 3, 4 => 0
  | 7, 4, 4 => 0
  | 8, 3, 4 => 24
  | 8, 4, 4 => 24
  | _, _, _ => eCSharp m 1

private def crossGhlmCKVal (m delta wA wY : ℕ) : ℕ :=
  let lo := min wA wY
  let hi := max wA wY
  match m, delta, lo, hi with
  | 6, 3, 1, 2 => 17
  | 6, 3, 2, 2 => 14
  | 7, 4, 1, 2 => 20
  | 7, 4, 2, 2 => 16
  | 8, 4, 1, 2 => 25
  | 8, 4, 2, 2 => 20
  | 8, 4, 1, 3 => 23
  | 9, 4, 1, 4 => 26
  | 9, 4, 2, 4 => 24
  | _, _, _, _ => eCSharp m 1

/- ### Engine Specifications `H1` and `H2` -/

private def TradeoffsAndTwoCycleMicro : Prop :=
  -- (1) Universal finite-`ZMod L` bitmask reflection bound `exactMaxT`
  (∀ (L d : ℕ) [NeZero L], 2 ≤ L → 1 ≤ d →
    ∀ (forb : ℕ → Bool) (S T : Finset (ZMod L)),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      (∀ s ∈ S, ∀ t ∈ T, forb (s - t).val = false) →
      T.card ≤ exactMaxT L d forb S.card) ∧
  -- (2) Universal finite-`ZMod` `r = 2` Kneser window incompatibility `exactKneserR2Forb`
  (∀ (m d1 d2 : ℕ) [NeZero (m + d1)] [NeZero (m + d2)], 5 ≤ m → 1 ≤ d1 → 1 ≤ d2 →
    ∀ (S1 T1 : Finset (ZMod (m + d1))) (S2 T2 : Finset (ZMod (m + d2))),
      (∀ x ∈ S1, ∀ t : ℕ, 2 ≤ t → t ≤ d1 + 1 → x + (t : ZMod (m + d1)) ∉ S1) →
      (∀ y ∈ T1, ∀ t : ℕ, 2 ≤ t → t ≤ d1 + 1 → y + (t : ZMod (m + d1)) ∉ T1) →
      (∀ x ∈ S2, ∀ t : ℕ, 2 ≤ t → t ≤ d2 + 1 → x + (t : ZMod (m + d2)) ∉ S2) →
      (∀ y ∈ T2, ∀ t : ℕ, 2 ≤ t → t ≤ d2 + 1 → y + (t : ZMod (m + d2)) ∉ T2) →
      exactKneserR2Forb m d1 d2 S1.card T1.card S2.card T2.card = true →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ m - 3 ∧
        (∃ s1 ∈ S1, ∃ t1 ∈ T1, s1 - t1 = (r : ZMod (m + d1))) ∧
        (∃ s2 ∈ S2, ∃ t2 ∈ T2, s2 - t2 = ((m - 2 - r : ℕ) : ZMod (m + d2)))) ∧
  -- (3) Exact `m = 5` joint two-cycle bound: `e(C_1) + e(C_2) + e_{12} <= 38`
  (∀ G : SimpleGraph (Fin 12 ⊕ Fin 12),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ i : Fin 6, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
    (∀ i : Fin 6, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩)) →
    (∀ i : Fin 6, G.Adj (Sum.inl ⟨6 + i.val, by omega⟩) (Sum.inr ⟨6 + i.val, by omega⟩)) →
    (∀ i : Fin 6, G.Adj (Sum.inr ⟨6 + i.val, by omega⟩)
      (Sum.inl ⟨6 + (i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩)) →
    ¬ (cycleGraph 10 ⊑ G) →
    (Finset.univ.filter fun p : Fin 12 × Fin 12 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 38) ∧
  -- (4) Exact `d1 = d2 = 1` two-cycle cross bounds for `m ∈ {6, 7, 8}`: `e_{12} <= 14, 16, 22`
  (∀ (m : ℕ) (_hm : m = 6 ∨ m = 7 ∨ m = 8),
    let L := m + 1
    let cap := if m = 6 then 14 else if m = 7 then 16 else 22
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ cap)

private def exactDmax (m d : ℕ) : ℕ :=
  exactMaxT (m + d) d (fun _ => false) 0

private def svBoundMicro (m d W0 : ℕ) : ℕ :=
  if m = 5 ∧ d = 1 then 16
  else if d = 1 ∨ d = 2 then singleVertexCKVal m d W0
  else eCSharp m d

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
            ((m1 >>> r1) &&& 1 == 1) && ((m2 >>> r2) &&& 1 == 1)

private def R1Micro (m : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ ∃ W0 : ℕ, W0 ≤ exactDmax m d ∧
  ∃ (R : SimpleGraph (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))
    (w : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d) → ℕ) (eC : ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w v ≤ W0) ∧
    eC ≤ svBoundMicro m d W0 ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v) ∧
    (d = 1 → m ≤ 8 → ∀ x y, R.Adj x y →
      (edgeCKVal m (w x) (w y) = 0 → False) ∧ eC ≤ edgeCKVal m (w x) (w y)) ∧
    (d = 1 → 6 ≤ m → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 →
      ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ m - 1 →
        (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
        eC ≤ crossGhlmCKVal m delta (w x) (w y)) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x)) ∧
    (∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (m + d) d forb (w x) ∧
        w x ≤ exactMaxT (m + d) d (fun r => forb ((m + d - r) % (m + d))) (w y))

def H1 : Prop :=
  Top2CoreEngine → BipGHLM → JacksonVZ → TradeoffAndZipperEngines →
    ∀ {R : SimpleGraph (Fin 25 ⊕ Fin 24)} {w : Fin 25 ⊕ Fin 24 → ℕ} {eC : ℕ},
      (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, 9 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) →
      (∀ v, w v ≤ 4) → eC ≤ 34 →
      35 * 34 ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v) →
      (∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 →
        ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 8 →
          (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
          eC ≤ crossGhlmCKVal 9 delta (w x) (w y)) →
      (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 10 → forb r = true → ∃ h : ℕ, 9 ≤ h ∧ h < 10 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (10 - r) + 1 = h) ∧
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 10 1 forb (w x)) →
      (∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 10 → forb r = true → ∃ h : ℕ, 9 ≤ h ∧ h < 10 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (10 - r) = h)) ∧
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT 10 1 forb (w x) ∧ w x ≤ exactMaxT 10 1 (fun r => forb ((10 - r) % 10)) (w y)) →
      False

def H2 : Prop :=
  Top2CoreEngine → BipGHLM → JacksonVZ → TradeoffAndZipperEngines →
    ∀ (d : ℕ), 1 ≤ d → d ≤ 7 → ∀ (W0 : ℕ), W0 ≤ exactDmax 9 d → ¬ (d = 1 ∧ W0 = 4) →
      ∀ (R : SimpleGraph (Fin (26 - d) ⊕ Fin (25 - d)))
        (w : Fin (26 - d) ⊕ Fin (25 - d) → ℕ) (eC : ℕ),
        (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ k : ℕ, 9 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) →
        (∀ v, w v ≤ W0) → eC ≤ svBoundMicro 9 d W0 →
        35 * 34 ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v) →
        (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
          (∀ r : ℕ, r < 9 + d → forb r = true → ∃ h : ℕ, 9 ≤ h ∧ h < 9 + d ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (9 + d - r) + 1 = h) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT (9 + d) d forb (w x)) →
        (∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
          (∀ r : ℕ, r < 9 + d → forb r = true → ∃ h : ℕ, 9 ≤ h ∧ h < 9 + d ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (9 + d - r) = h)) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
          w y ≤ exactMaxT (9 + d) d forb (w x) ∧ w x ≤ exactMaxT (9 + d) d (fun r => forb ((9 + d - r) % (9 + d))) (w y)) →
        False

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 ht2 _hfe hghlm hjvz htz _htp _htm hR1
  rcases hR1 with ⟨d, hd1, hd7, W0, hW0, R, w, eC, hRb, hRf, hw, heC, hEdge, _hedge, hcross, hsame, hopp⟩
  by_cases h14 : d = 1 ∧ W0 = 4
  · rcases h14 with ⟨rfl, rfl⟩
    exact h1 ht2 hghlm hjvz htz hRb hRf hw (heC.trans (by decide)) hEdge (hcross rfl (by omega)) hsame hopp
  · exact h2 ht2 hghlm hjvz htz d hd1 hd7 W0 hW0 h14 R w eC hRb hRf hw heC hEdge hsame hopp

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1
