import OMAStatements.S_mo_438172

namespace OMA.S_mo_438172

/-! ### Basic Abelian Group & Sign Helpers -/

private theorem ab_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_neg_cancel (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h := G.neg_add_cancel G.zero
  rwa [ab_add_zero] at h

private theorem ab_neg_neg (G : AbGrp) (a : G.Carrier) : G.neg (G.neg a) = a := by
  have h : G.add (G.neg (G.neg a)) (G.add (G.neg a) a) = G.add (G.neg (G.neg a)) G.zero := by
    rw [G.neg_add_cancel]
  rw [← G.add_assoc, G.neg_add_cancel, G.zero_add, ab_add_zero] at h
  exact h.symm

private theorem ab_neg_add (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
        G.add_assoc a (G.neg b) b, G.neg_add_cancel, ab_add_zero, G.neg_add_cancel]
  have h2 : G.add (G.add (G.neg a) (G.neg b)) (G.add (G.add a b) (G.neg (G.add a b))) =
      G.add (G.add (G.neg a) (G.neg b)) G.zero := by
    rw [ab_add_neg_cancel]
  rw [← G.add_assoc, h, G.zero_add, ab_add_zero] at h2
  exact h2

private theorem ab_sub_eq_zero (G : AbGrp) {a b : G.Carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h2 : G.add (G.add a (G.neg b)) b = G.add G.zero b := congrArg (fun z => G.add z b) h
  rw [G.add_assoc, G.neg_add_cancel, ab_add_zero, G.zero_add] at h2
  exact h2

private theorem signNeg_zero (G : AbGrp) (p : Nat) : signNeg G p G.zero = G.zero := by
  unfold signNeg
  split
  · rfl
  · exact ab_neg_zero G

private theorem signNeg_add (G : AbGrp) (p : Nat) (a b : G.Carrier) :
    signNeg G p (G.add a b) = G.add (signNeg G p a) (signNeg G p b) := by
  unfold signNeg
  split
  · rfl
  · exact ab_neg_add G a b

private theorem signNeg_neg (G : AbGrp) (p : Nat) (a : G.Carrier) :
    signNeg G p (G.neg a) = G.neg (signNeg G p a) := by
  unfold signNeg
  split
  · rfl
  · rfl

private theorem signNeg_succ (G : AbGrp) (p : Nat) (a : G.Carrier) :
    signNeg G (p + 1) a = G.neg (signNeg G p a) := by
  unfold signNeg
  by_cases h : p % 2 = 0
  · have h1 : (p + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (p + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, ab_neg_neg]

private theorem signNeg_invol (G : AbGrp) (p : Nat) (a : G.Carrier) :
    signNeg G p (signNeg G p a) = a := by
  unfold signNeg
  split
  · rfl
  · exact ab_neg_neg G a

private theorem map_signNeg {G H : AbGrp} (f : AbHom G H) (p : Nat) (a : G.Carrier) :
    f.toFun (signNeg G p a) = signNeg H p (f.toFun a) := by
  unfold signNeg
  split
  · rfl
  · exact f.map_neg a

/-! ### Part 1.1: Total Complex `totComplex K` -/

private def totDiffHom (K : Bicomplex) (n : Nat) : AbHom (TotGrp K n) (TotGrp K (n + 1)) where
  toFun := totDiffFun K n
  map_zero := by
    funext p q h
    match p, q with
    | 0, 0 => omega
    | 0, q' + 1 => exact (K.dv 0 q').map_zero
    | p' + 1, 0 => exact (K.dh p' 0).map_zero
    | p' + 1, q' + 1 =>
      dsimp only [totDiffFun, TotGrp]
      rw [(K.dh p' (q' + 1)).map_zero, (K.dv (p' + 1) q').map_zero, signNeg_zero,
          (K.obj (p' + 1) (q' + 1)).zero_add]
  map_add a b := by
    funext p q h
    match p, q with
    | 0, 0 => omega
    | 0, q' + 1 => exact (K.dv 0 q').map_add _ _
    | p' + 1, 0 => exact (K.dh p' 0).map_add _ _
    | p' + 1, q' + 1 =>
      dsimp only [totDiffFun, TotGrp]
      rw [(K.dh p' (q' + 1)).map_add, (K.dv (p' + 1) q').map_add, signNeg_add]
      let G := K.obj (p' + 1) (q' + 1)
      let x1 := (K.dh p' (q' + 1)).toFun (a p' (q' + 1) (by omega))
      let x2 := (K.dh p' (q' + 1)).toFun (b p' (q' + 1) (by omega))
      let y1 := signNeg G (p' + 1) ((K.dv (p' + 1) q').toFun (a (p' + 1) q' (by omega)))
      let y2 := signNeg G (p' + 1) ((K.dv (p' + 1) q').toFun (b (p' + 1) q' (by omega)))
      change G.add (G.add x1 x2) (G.add y1 y2) = G.add (G.add x1 y1) (G.add x2 y2)
      rw [G.add_assoc, ← G.add_assoc x2 y1 y2, G.add_comm x2 y1, G.add_assoc y1 x2 y2, ← G.add_assoc]
  map_neg a := by
    funext p q h
    match p, q with
    | 0, 0 => omega
    | 0, q' + 1 => exact (K.dv 0 q').map_neg _
    | p' + 1, 0 => exact (K.dh p' 0).map_neg _
    | p' + 1, q' + 1 =>
      dsimp only [totDiffFun, TotGrp]
      rw [(K.dh p' (q' + 1)).map_neg, (K.dv (p' + 1) q').map_neg, signNeg_neg, ab_neg_add]

private theorem totDiffFun_sq (K : Bicomplex) (n : Nat) (x : TotCarrier K n) :
    totDiffFun K (n + 1) (totDiffFun K n x) = (TotGrp K (n + 2)).zero := by
  funext p q h
  match p, q with
  | 0, 0 => omega
  | 0, 1 => omega
  | 1, 0 => omega
  | 0, q' + 2 =>
    dsimp only [totDiffFun, TotGrp]
    exact K.dv_sq 0 q' _
  | p' + 2, 0 =>
    dsimp only [totDiffFun, TotGrp]
    exact K.dh_sq p' 0 _
  | 1, 1 =>
    dsimp only [totDiffFun, TotGrp]
    rw [K.comm 0 0, signNeg_succ, signNeg, if_pos rfl, ab_add_neg_cancel]
  | 1, q' + 2 =>
    dsimp only [totDiffFun, TotGrp]
    rw [(K.dv 1 (q' + 1)).map_add, map_signNeg, K.dv_sq 1 q', signNeg_zero, ab_add_zero,
        K.comm 0 (q' + 1), signNeg_succ, signNeg, if_pos rfl, ab_add_neg_cancel]
  | p' + 2, 1 =>
    dsimp only [totDiffFun, TotGrp]
    rw [(K.dh (p' + 1) 1).map_add, K.dh_sq p' 1, (K.obj (p' + 2) 1).zero_add,
        map_signNeg, K.comm (p' + 1) 0, signNeg_succ _ (p' + 1), ab_add_neg_cancel]
  | p' + 2, q' + 2 =>
    dsimp only [totDiffFun, TotGrp]
    rw [(K.dh (p' + 1) (q' + 2)).map_add, K.dh_sq p' (q' + 2), (K.obj (p' + 2) (q' + 2)).zero_add,
        map_signNeg, (K.dv (p' + 2) (q' + 1)).map_add, map_signNeg, K.dv_sq (p' + 2) q',
        signNeg_zero, ab_add_zero, K.comm (p' + 1) (q' + 1), signNeg_succ _ (p' + 1), ab_add_neg_cancel]

private def totComplex (K : Bicomplex) : CochainComplex where
  obj n := TotGrp K n
  d n := totDiffHom K n
  d_sq n x := totDiffFun_sq K n x

private theorem ab_sub_sub_cancel (G : AbGrp) (w' w dv : G.Carrier) :
    G.add (G.add w' (G.neg (G.add w (G.neg dv)))) (G.neg dv) = G.add w' (G.neg w) := by
  rw [ab_neg_add, ab_neg_neg, G.add_assoc, G.add_assoc, ab_add_neg_cancel, ab_add_zero]

private theorem totDiffFun_sub_d (K : Bicomplex) (m : Nat)
    (w : (TotGrp K (m + 1)).Carrier) (v : (TotGrp K m).Carrier) :
    totDiffFun K (m + 1) ((TotGrp K (m + 1)).add w ((TotGrp K (m + 1)).neg (totDiffFun K m v))) =
    totDiffFun K (m + 1) w := by
  let dv : (TotGrp K (m + 1)).Carrier := totDiffFun K m v
  change (totDiffHom K (m + 1)).toFun ((TotGrp K (m + 1)).add w ((TotGrp K (m + 1)).neg dv)) = _
  rw [(totDiffHom K (m + 1)).map_add w ((TotGrp K (m + 1)).neg dv),
      (totDiffHom K (m + 1)).map_neg dv]
  have hsq : (totDiffHom K (m + 1)).toFun dv = (TotGrp K (m + 2)).zero := totDiffFun_sq K m v
  rw [hsq, ab_neg_zero, ab_add_zero]
  rfl

private def abCastHom {G H : AbGrp} (h : G = H) : AbHom G H := by
  subst h
  exact { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }

private theorem cohomologous_refl (C : CochainComplex) (n : Nat) (x : (C.obj n).Carrier) :
    Cohomologous C n x x := by
  unfold Cohomologous
  rw [ab_add_neg_cancel]
  cases n with
  | zero => rfl
  | succ m => exact ⟨(C.obj m).zero, (C.d m).map_zero⟩

private theorem isTotComplex_totComplex (K : Bicomplex) : IsTotComplex K (totComplex K) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-! ### Part 1.2: Vertical Edge Map & Acyclic-Row Quasi-Isomorphism -/

private def vertEdgeFun (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A)
    (n : Nat) (a : (A.obj n).Carrier) : TotCarrier K n
  | 0, q, h => cast (congrArg (fun m => (K.obj 0 m).Carrier) (by omega : n = q)) ((ε.eps n).toFun a)
  | _ + 1, _, _ => (K.obj _ _).zero

private def vertEdgeHom (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A) (n : Nat) :
    AbHom (A.obj n) (TotGrp K n) where
  toFun := vertEdgeFun K A ε n
  map_zero := by
    funext p q h
    match p with
    | 0 =>
      dsimp only [vertEdgeFun, TotGrp]
      have hq : n = q := by omega
      subst hq
      exact (ε.eps n).map_zero
    | p' + 1 => rfl
  map_add a b := by
    funext p q h
    match p with
    | 0 =>
      dsimp only [vertEdgeFun, TotGrp]
      have hq : n = q := by omega
      subst hq
      exact (ε.eps n).map_add a b
    | p' + 1 =>
      dsimp only [vertEdgeFun, TotGrp]
      exact ((K.obj (p' + 1) q).zero_add _).symm
  map_neg a := by
    funext p q h
    match p with
    | 0 =>
      dsimp only [vertEdgeFun, TotGrp]
      have hq : n = q := by omega
      subst hq
      exact (ε.eps n).map_neg a
    | p' + 1 =>
      dsimp only [vertEdgeFun, TotGrp]
      exact (ab_neg_zero (K.obj (p' + 1) q)).symm

private def vertEdgeMap (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A) :
    CochainMap A (totComplex K) where
  f := vertEdgeHom K A ε
  comm n a := by
    funext p q h
    match p, q with
    | 0, 0 => omega
    | 0, q' + 1 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, vertEdgeHom, vertEdgeFun]
      have hq : n = q' := by omega
      subst hq
      exact ε.comm_dv n a
    | 1, 0 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, vertEdgeHom, vertEdgeFun]
      have hn : n = 0 := by omega
      subst hn
      exact ε.dh_eps 0 a
    | 1, q' + 1 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, vertEdgeHom, vertEdgeFun]
      have hq : n = q' + 1 := by omega
      subst hq
      change (K.obj 1 (q' + 1)).add ((K.dh 0 (q' + 1)).toFun ((ε.eps (q' + 1)).toFun a))
        (signNeg (K.obj 1 (q' + 1)) 1 ((K.dv 1 q').toFun (K.obj 1 q').zero)) = (K.obj 1 (q' + 1)).zero
      rw [ε.dh_eps (q' + 1) a, (K.dv 1 q').map_zero, signNeg_zero, (K.obj 1 (q' + 1)).zero_add]
    | p' + 2, 0 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, vertEdgeHom, vertEdgeFun]
      exact (K.dh (p' + 1) 0).map_zero
    | p' + 2, q' + 1 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, vertEdgeHom, vertEdgeFun]
      rw [(K.dh (p' + 1) (q' + 1)).map_zero, (K.dv (p' + 2) q').map_zero, signNeg_zero,
          (K.obj (p' + 2) (q' + 1)).zero_add]

/-- Single-cell element in `Tot^m(K)` supported at `(p0, q0)` with value `u`. -/
private def singleCell (K : Bicomplex) (m p0 q0 : Nat) (_h0 : p0 + q0 = m)
    (u : (K.obj p0 q0).Carrier) : TotCarrier K m :=
  fun p q _ =>
    if hp : p = p0 then
      if hq : q = q0 then
        cast (by rw [hp, hq]) u
      else (K.obj p q).zero
    else (K.obj p q).zero

private theorem singleCell_self (K : Bicomplex) (m p0 q0 : Nat) (h0 : p0 + q0 = m)
    (u : (K.obj p0 q0).Carrier) :
    singleCell K m p0 q0 h0 u p0 q0 h0 = u := by
  dsimp only [singleCell]
  rw [dif_pos rfl, dif_pos rfl]
  rfl

private theorem singleCell_ne (K : Bicomplex) (m p0 q0 : Nat) (h0 : p0 + q0 = m)
    (u : (K.obj p0 q0).Carrier) (p q : Nat) (h : p + q = m) (hne : p ≠ p0) :
    singleCell K m p0 q0 h0 u p q h = (K.obj p q).zero := by
  dsimp only [singleCell]
  rw [dif_neg hne]

/-- Clearing lemma for exact rows: any `w ∈ Tot^n(K)` whose `D_{tot}(w)` vanishes for `p ≥ 1`
is cohomologous to some `w' ∈ Tot^n(K)` supported only at `p = 0`. -/
private theorem clear_rows (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A)
    (hrows : HasExactRows K A ε) (n : Nat) :
    ∀ (r : Nat) (w : TotCarrier K n),
      (∀ p q (h : p + q = n + 1), 1 ≤ p → totDiffFun K n w p q h = (K.obj p q).zero) →
      (∀ p q (h : p + q = n), r < p → w p q h = (K.obj p q).zero) →
      ∃ w' : TotCarrier K n,
        Cohomologous (totComplex K) n w' w ∧
        totDiffFun K n w' = totDiffFun K n w ∧
        ∀ p q (h : p + q = n), 1 ≤ p → w' p q h = (K.obj p q).zero := by
  intro r
  induction r with
  | zero =>
    intro w _ hsupp
    exact ⟨w, cohomologous_refl (totComplex K) n w, rfl, fun p q h hp => hsupp p q h hp⟩
  | succ r' ih =>
    intro w hdw hsupp
    by_cases hrn : r' + 1 ≤ n
    · let q0 := n - (r' + 1)
      have hq0 : r' + 1 + q0 = n := by omega
      have hdh0 : (K.dh (r' + 1) q0).toFun (w (r' + 1) q0 hq0) = (K.obj (r' + 2) q0).zero := by
        have hgen : ∀ (q0' : Nat) (hq0' : r' + 1 + q0' = n),
            (K.dh (r' + 1) q0').toFun (w (r' + 1) q0' hq0') = (K.obj (r' + 2) q0').zero := by
          intro q0' hq0'
          have hstep := hdw (r' + 2) q0' (by omega) (by omega)
          cases q0' with
          | zero => exact hstep
          | succ q' =>
            dsimp only [totDiffFun] at hstep
            have hw0 : w (r' + 2) q' (by omega) = (K.obj (r' + 2) q').zero :=
              hsupp (r' + 2) q' (by omega) (by omega)
            rw [hw0, (K.dv (r' + 2) q').map_zero, signNeg_zero, ab_add_zero] at hstep
            exact hstep
        exact hgen q0 hq0
      obtain ⟨u, hu⟩ := (hrows.2.2 r' q0 (w (r' + 1) q0 hq0)).mp hdh0
      cases n with
      | zero => omega
      | succ m =>
        let v : (TotGrp K m).Carrier := singleCell K m r' q0 (by omega) u
        let dv : (TotGrp K (m + 1)).Carrier := totDiffFun K m v
        let w1 : (TotGrp K (m + 1)).Carrier := (TotGrp K (m + 1)).add w ((TotGrp K (m + 1)).neg dv)
        have hdw1 : totDiffFun K (m + 1) w1 = totDiffFun K (m + 1) w :=
          totDiffFun_sub_d K m w v
        have hsupp1 : ∀ p q (h : p + q = m + 1), r' < p → w1 p q h = (K.obj p q).zero := by
          intro p q h hp
          by_cases hpeq : p = r' + 1
          · subst hpeq
            have hqeq : q = q0 := by omega
            subst hqeq
            have hdv_eq : dv (r' + 1) q0 h = w (r' + 1) q0 hq0 := by
              have hgen : ∀ (q0' : Nat) (hq0' : r' + 1 + q0' = m + 1)
                  (u' : (K.obj r' q0').Carrier)
                  (hu' : (K.dh r' q0').toFun u' = w (r' + 1) q0' hq0'),
                  totDiffFun K m (singleCell K m r' q0' (by omega) u') (r' + 1) q0' hq0' = w (r' + 1) q0' hq0' := by
                intro q0' hq0' u' hu'
                cases q0' with
                | zero =>
                  dsimp only [totDiffFun]
                  rw [singleCell_self]; exact hu'
                | succ q' =>
                  dsimp only [totDiffFun]
                  rw [singleCell_self, singleCell_ne K m r' (q' + 1) (by omega) u' (r' + 1) q' (by omega) (by omega),
                      (K.dv (r' + 1) q').map_zero, signNeg_zero, ab_add_zero]
                  exact hu'
              exact hgen q0 hq0 u hu
            dsimp only [w1, TotGrp]
            rw [hdv_eq]
            exact ab_add_neg_cancel (K.obj (r' + 1) q0) _
          · have hpbig : r' + 1 < p := by omega
            have hw0 : w p q h = (K.obj p q).zero := hsupp p q h hpbig
            have hdv0 : dv p q h = (K.obj p q).zero := by
              match p, q with
              | 0, _ => omega
              | p' + 1, 0 =>
                dsimp only [dv, totDiffFun, v]
                rw [singleCell_ne K m r' q0 (by omega) u p' 0 (by omega) (by omega), (K.dh p' 0).map_zero]
              | p' + 1, q' + 1 =>
                dsimp only [dv, totDiffFun, v]
                rw [singleCell_ne K m r' q0 (by omega) u p' (q' + 1) (by omega) (by omega),
                    singleCell_ne K m r' q0 (by omega) u (p' + 1) q' (by omega) (by omega),
                    (K.dh p' (q' + 1)).map_zero, (K.dv (p' + 1) q').map_zero, signNeg_zero,
                    (K.obj (p' + 1) (q' + 1)).zero_add]
            dsimp only [w1, TotGrp]
            rw [hw0, hdv0, ab_neg_zero, (K.obj p q).zero_add]
        obtain ⟨w', hcoh', hdw', hsupp'⟩ := ih w1 (by rw [hdw1]; exact hdw) hsupp1
        refine ⟨w', ?_, by rw [hdw', hdw1], hsupp'⟩
        obtain ⟨v', hv'⟩ := hcoh'
        dsimp only [totComplex] at v' hv' ⊢
        refine ⟨(TotGrp K m).add v' ((TotGrp K m).neg v), ?_⟩
        rw [(totDiffHom K m).map_add, (totDiffHom K m).map_neg, hv']
        exact ab_sub_sub_cancel (TotGrp K (m + 1)) w' w dv
    · exact ih w hdw (fun p q h hp => hsupp p q h (by omega))

private theorem vertEdge_quasiIso (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A)
    (hrows : HasExactRows K A ε) : IsQuasiIso (vertEdgeMap K A ε) := by
  intro n
  constructor
  · -- Injectivity on cohomology
    intro a ha hcob
    cases n with
    | zero =>
      have h0 : vertEdgeFun K A ε 0 a 0 0 rfl = (K.obj 0 0).zero := congrFun (congrFun (congrFun hcob 0) 0) rfl
      dsimp only [vertEdgeFun] at h0
      exact hrows.1 0 a (A.obj 0).zero (by rw [(ε.eps 0).map_zero]; exact h0)
    | succ m =>
      obtain ⟨w, hw⟩ := hcob
      have hdw : ∀ p q (h : p + q = m + 1), 1 ≤ p → totDiffFun K m w p q h = (K.obj p q).zero := by
        intro p q h hp
        have hstep := congrFun (congrFun (congrFun hw p) q) h
        cases p with
        | zero => omega
        | succ p' =>
          dsimp only [totComplex, totDiffHom, vertEdgeMap, vertEdgeHom, vertEdgeFun] at hstep
          exact hstep
      obtain ⟨w', _, hdw', hsupp'⟩ := clear_rows K A ε hrows m m w hdw (fun p q h hp => by omega)
      have hdh0 : (K.dh 0 m).toFun (w' 0 m (by omega)) = (K.obj 1 m).zero := by
        have hstep := hdw 1 m (by omega) (by omega)
        rw [← hdw'] at hstep
        cases m with
        | zero => exact hstep
        | succ m' =>
          dsimp only [totDiffFun] at hstep
          rw [hsupp' 1 m' (by omega) (by omega), (K.dv 1 m').map_zero, signNeg_zero, ab_add_zero] at hstep
          exact hstep
      obtain ⟨b, hb⟩ := (hrows.2.1 m (w' 0 m (by omega))).mp hdh0
      refine ⟨b, ?_⟩
      have h0 : totDiffFun K m w' 0 (m + 1) (by omega) = (ε.eps (m + 1)).toFun a := by
        rw [hdw']
        have hstep := congrFun (congrFun (congrFun hw 0) (m + 1)) (by omega)
        dsimp only [totComplex, totDiffHom, vertEdgeMap, vertEdgeHom, vertEdgeFun] at hstep
        exact hstep
      dsimp only [totDiffFun] at h0
      rw [← hb, ε.comm_dv m b] at h0
      exact hrows.1 (m + 1) ((A.d m).toFun b) a h0
  · -- Surjectivity on cohomology
    intro y hy
    have hdy : ∀ p q (h : p + q = n + 1), 1 ≤ p → totDiffFun K n y p q h = (K.obj p q).zero := by
      intro p q h _
      exact congrFun (congrFun (congrFun hy p) q) h
    obtain ⟨y', hcoh, hdy', hsupp⟩ := clear_rows K A ε hrows n n y hdy (fun p q h hp => by omega)
    have hdh0 : (K.dh 0 n).toFun (y' 0 n (by omega)) = (K.obj 1 n).zero := by
      have hstep := hdy 1 n (by omega) (by omega)
      rw [← hdy'] at hstep
      cases n with
      | zero => exact hstep
      | succ m =>
        dsimp only [totDiffFun] at hstep
        rw [hsupp 1 m (by omega) (by omega), (K.dv 1 m).map_zero, signNeg_zero, ab_add_zero] at hstep
        exact hstep
    obtain ⟨a, ha⟩ := (hrows.2.1 n (y' 0 n (by omega))).mp hdh0
    have hcoc : IsCocycle A n a := by
      have h0 : totDiffFun K n y' 0 (n + 1) (by omega) = (K.obj 0 (n + 1)).zero := by
        rw [hdy']
        exact congrFun (congrFun (congrFun hy 0) (n + 1)) (by omega)
      dsimp only [totDiffFun] at h0
      rw [← ha, ε.comm_dv n a] at h0
      exact hrows.1 (n + 1) ((A.d n).toFun a) (A.obj (n + 1)).zero (by rw [h0, (ε.eps (n + 1)).map_zero])
    have hphi : ((vertEdgeMap K A ε).f n).toFun a = y' := by
      funext p q h
      cases p with
      | zero =>
        dsimp only [vertEdgeMap, vertEdgeHom, vertEdgeFun]
        have hq : n = q := by omega
        subst hq
        exact ha
      | succ p' =>
        dsimp only [vertEdgeMap, vertEdgeHom, vertEdgeFun]
        exact (hsupp (p' + 1) q h (by omega)).symm
    refine ⟨a, hcoc, ?_⟩
    rw [hphi]
    exact hcoh

/-! ### Part 1.3: Mayer-Vietoris / Long Exact Sequence of a Short Exact Sequence -/

private theorem part1_mayer_vietoris (A B C : CochainComplex) (S : ShortExactCochain A B C) (n : Nat) :
    (∀ b, IsCocycle B n b → IsCoboundary C n ((S.p.f n).toFun b) →
      ∃ a, IsCocycle A n a ∧ Cohomologous B n ((S.i.f n).toFun a) b) ∧
    (∀ c, IsCocycle C n c →
      ∃ a, IsCocycle A (n + 1) a ∧
        (IsCoboundary A (n + 1) a ↔
          ∃ b, IsCocycle B n b ∧ Cohomologous C n ((S.p.f n).toFun b) c) ∧
        IsCoboundary B (n + 1) ((S.i.f (n + 1)).toFun a)) ∧
    (∀ a, IsCocycle A (n + 1) a → IsCoboundary B (n + 1) ((S.i.f (n + 1)).toFun a) →
      ∃ (c : (C.obj n).Carrier) (b : (B.obj n).Carrier),
        IsCocycle C n c ∧ (S.p.f n).toFun b = c ∧
        (S.i.f (n + 1)).toFun a = (B.d n).toFun b) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Exactness at H^n(B)
    intro b hb hcob
    cases n with
    | zero =>
      obtain ⟨a, ha⟩ := (S.exact 0 b).mp hcob
      have hcoc : IsCocycle A 0 a := by
        apply S.i_inj 1
        rw [(S.i.f 1).map_zero, ← S.i.comm 0 a, ha]
        exact hb
      refine ⟨a, hcoc, ?_⟩
      unfold Cohomologous IsCoboundary
      rw [ha, ab_add_neg_cancel]
    | succ m =>
      obtain ⟨c', hc'⟩ := hcob
      obtain ⟨b', hb'⟩ := S.p_surj m c'
      let b1 := (B.obj (m + 1)).add b ((B.obj (m + 1)).neg ((B.d m).toFun b'))
      have hp1 : (S.p.f (m + 1)).toFun b1 = (C.obj (m + 1)).zero := by
        dsimp only [b1]
        rw [(S.p.f (m + 1)).map_add, (S.p.f (m + 1)).map_neg, ← S.p.comm m b', hb', hc',
            ab_add_neg_cancel]
      obtain ⟨a, ha⟩ := (S.exact (m + 1) b1).mp hp1
      have hcoc : IsCocycle A (m + 1) a := by
        apply S.i_inj (m + 2)
        rw [(S.i.f (m + 2)).map_zero, ← S.i.comm (m + 1) a, ha]
        dsimp only [b1]
        rw [(B.d (m + 1)).map_add, (B.d (m + 1)).map_neg, hb, B.d_sq m b', ab_neg_zero,
            (B.obj (m + 2)).zero_add]
      refine ⟨a, hcoc, ?_⟩
      refine ⟨(B.obj m).neg b', ?_⟩
      rw [(B.d m).map_neg, ha]
      let G := B.obj (m + 1)
      change G.neg ((B.d m).toFun b') = G.add (G.add b (G.neg ((B.d m).toFun b'))) (G.neg b)
      rw [G.add_comm b, G.add_assoc, ab_add_neg_cancel, ab_add_zero]
  · -- Connecting map δ and exactness at H^n(C)
    intro c hc
    obtain ⟨b0, hb0⟩ := S.p_surj n c
    have hpd : (S.p.f (n + 1)).toFun ((B.d n).toFun b0) = (C.obj (n + 1)).zero := by
      rw [← S.p.comm n b0, hb0]
      exact hc
    obtain ⟨a, ha⟩ := (S.exact (n + 1) ((B.d n).toFun b0)).mp hpd
    have hcoc : IsCocycle A (n + 1) a := by
      apply S.i_inj (n + 2)
      rw [(S.i.f (n + 2)).map_zero, ← S.i.comm (n + 1) a, ha]
      exact B.d_sq n b0
    refine ⟨a, hcoc, ?_, ⟨b0, ha.symm⟩⟩
    constructor
    · rintro ⟨a', ha'⟩
      let b := (B.obj n).add b0 ((B.obj n).neg ((S.i.f n).toFun a'))
      have hbcoc : IsCocycle B n b := by
        unfold IsCocycle
        dsimp only [b]
        rw [(B.d n).map_add, (B.d n).map_neg, S.i.comm n a', ha', ha, ab_add_neg_cancel]
      have hpb : (S.p.f n).toFun b = c := by
        dsimp only [b]
        rw [(S.p.f n).map_add, (S.p.f n).map_neg, hb0, (S.exact n _).mpr ⟨a', rfl⟩,
            ab_neg_zero, ab_add_zero]
      refine ⟨b, hbcoc, ?_⟩
      unfold Cohomologous
      rw [hpb, ab_add_neg_cancel]
      cases n with
      | zero => rfl
      | succ m => exact ⟨(C.obj m).zero, (C.d m).map_zero⟩
    · rintro ⟨b, hbcoc, hcoh⟩
      cases n with
      | zero =>
        have hpb : (S.p.f 0).toFun b = c := ab_sub_eq_zero (C.obj 0) hcoh
        have hpdiff : (S.p.f 0).toFun ((B.obj 0).add b0 ((B.obj 0).neg b)) = (C.obj 0).zero := by
          rw [(S.p.f 0).map_add, (S.p.f 0).map_neg, hb0, hpb, ab_add_neg_cancel]
        obtain ⟨a', ha'⟩ := (S.exact 0 _).mp hpdiff
        refine ⟨a', ?_⟩
        apply S.i_inj 1
        rw [← S.i.comm 0 a', ha', (B.d 0).map_add, (B.d 0).map_neg, hbcoc, ab_neg_zero, ab_add_zero]
        exact ha.symm
      | succ m =>
        obtain ⟨c', hc'⟩ := hcoh
        obtain ⟨b', hb'⟩ := S.p_surj m c'
        let b1 := (B.obj (m + 1)).add b ((B.obj (m + 1)).neg ((B.d m).toFun b'))
        have hpb1 : (S.p.f (m + 1)).toFun b1 = c := by
          dsimp only [b1]
          rw [(S.p.f (m + 1)).map_add, (S.p.f (m + 1)).map_neg, ← S.p.comm m b', hb', hc']
          let G := C.obj (m + 1)
          change G.add ((S.p.f (m + 1)).toFun b) (G.neg (G.add ((S.p.f (m + 1)).toFun b) (G.neg c))) = c
          rw [ab_neg_add, ab_neg_neg, ← G.add_assoc, ab_add_neg_cancel, G.zero_add]
        have hpdiff : (S.p.f (m + 1)).toFun ((B.obj (m + 1)).add b0 ((B.obj (m + 1)).neg b1)) =
            (C.obj (m + 1)).zero := by
          rw [(S.p.f (m + 1)).map_add, (S.p.f (m + 1)).map_neg, hb0, hpb1, ab_add_neg_cancel]
        obtain ⟨a', ha'⟩ := (S.exact (m + 1) _).mp hpdiff
        refine ⟨a', ?_⟩
        apply S.i_inj (m + 2)
        rw [← S.i.comm (m + 1) a', ha', (B.d (m + 1)).map_add, (B.d (m + 1)).map_neg]
        have hdb1 : (B.d (m + 1)).toFun b1 = (B.obj (m + 2)).zero := by
          dsimp only [b1]
          rw [(B.d (m + 1)).map_add, (B.d (m + 1)).map_neg, hbcoc, B.d_sq m b',
              ab_neg_zero, (B.obj (m + 2)).zero_add]
        rw [hdb1, ab_neg_zero, ab_add_zero]
        exact ha.symm
  · -- Exactness at H^{n+1}(A)
    intro a _ ⟨b, hb⟩
    refine ⟨(S.p.f n).toFun b, b, ?_, rfl, hb.symm⟩
    unfold IsCocycle
    rw [S.p.comm n b, hb]
    exact (S.exact (n + 1) _).mpr ⟨a, rfl⟩

/-! ### Part 2: Dold-Kan Eilenberg-MacLane Object & Delooping -/

private theorem part2_em (F : AbGrp) (n : Nat) :
    (∀ x : ((EMComplex F n).obj n).Carrier,
      IsCocycle (EMComplex F n) n x ∧
      (∀ y, Cohomologous (EMComplex F n) n x y ↔ x = y)) ∧
    (∀ k, k ≠ n → ∀ x : ((EMComplex F n).obj k).Carrier,
      IsCocycle (EMComplex F n) k x → IsCoboundary (EMComplex F n) k x) ∧
    (∃ φ : CochainMap (shiftDown (EMComplex F (n + 1))) (EMComplex F n), IsQuasiIso φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨rfl, fun y => ?_⟩
    unfold Cohomologous
    cases n with
    | zero =>
      unfold IsCoboundary
      exact ⟨fun h => ab_sub_eq_zero _ h, fun h => by rw [h, ab_add_neg_cancel]⟩
    | succ m =>
      unfold IsCoboundary
      constructor
      · rintro ⟨_, hy⟩
        exact ab_sub_eq_zero _ hy.symm
      · intro h
        refine ⟨((EMComplex F (m + 1)).obj m).zero, ?_⟩
        rw [h, ab_add_neg_cancel]
        rfl
  · intro k hne x _
    have hzero : ∀ {G : AbGrp}, G = ZeroGrp → ∀ y : G.Carrier, y = G.zero := by
      intro G hG y; subst hG; cases y; rfl
    have hk0 : (EMComplex F n).obj k = ZeroGrp := if_neg hne
    have hx0 : x = ((EMComplex F n).obj k).zero := hzero hk0 x
    cases k with
    | zero => exact hx0
    | succ m =>
      refine ⟨((EMComplex F n).obj m).zero, ?_⟩
      exact hx0.symm
  · have hobj : ∀ k, (shiftDown (EMComplex F (n + 1))).obj k = (EMComplex F n).obj k := by
      intro k
      dsimp only [shiftDown, EMComplex]
      by_cases hk : k = n
      · subst hk; rw [if_pos rfl, if_pos rfl]
      · have hk1 : k + 1 ≠ n + 1 := by omega
        rw [if_neg hk1, if_neg hk]
    let φ : CochainMap (shiftDown (EMComplex F (n + 1))) (EMComplex F n) :=
      { f := fun k => abCastHom (hobj k)
        comm := fun k x => ((abCastHom (hobj (k + 1))).map_zero).symm }
    refine ⟨φ, fun k => ?_⟩
    have hcast_inj : ∀ {G H : AbGrp} (h : G = H) (x : G.Carrier),
        (abCastHom h).toFun x = H.zero → x = G.zero := by
      intro G H h x hx; subst h; exact hx
    have hcast_surj : ∀ {G H : AbGrp} (h : G = H) (y : H.Carrier),
        ∃ x : G.Carrier, (abCastHom h).toFun x = y := by
      intro G H h y; subst h; exact ⟨y, rfl⟩
    constructor
    · intro x _ hcob
      cases k with
      | zero => exact hcast_inj (hobj 0) x hcob
      | succ m =>
        obtain ⟨_, hy⟩ := hcob
        refine ⟨((shiftDown (EMComplex F (n + 1))).obj m).zero, ?_⟩
        exact (hcast_inj (hobj (m + 1)) x hy.symm).symm
    · intro y _
      obtain ⟨x, hx⟩ := hcast_surj (hobj k) y
      refine ⟨x, rfl, ?_⟩
      rw [hx]
      exact cohomologous_refl (EMComplex F n) k y

/-! ### Part 3: Horizontal Edge Map & Acyclic-Column Quasi-Isomorphism -/

private def horizEdgeFun (K : Bicomplex) (C : CochainComplex) (η : HorizAugmentation K C)
    (n : Nat) (c : (C.obj n).Carrier) : TotCarrier K n
  | p, 0, h => cast (congrArg (fun m => (K.obj m 0).Carrier) (by omega : n = p)) ((η.eta n).toFun c)
  | _, _ + 1, _ => (K.obj _ _).zero

private def horizEdgeHom (K : Bicomplex) (C : CochainComplex) (η : HorizAugmentation K C) (n : Nat) :
    AbHom (C.obj n) (TotGrp K n) where
  toFun := horizEdgeFun K C η n
  map_zero := by
    funext p q h
    match q with
    | 0 =>
      dsimp only [horizEdgeFun, TotGrp]
      have hp : n = p := by omega
      subst hp
      exact (η.eta n).map_zero
    | q' + 1 => rfl
  map_add a b := by
    funext p q h
    match q with
    | 0 =>
      dsimp only [horizEdgeFun, TotGrp]
      have hp : n = p := by omega
      subst hp
      exact (η.eta n).map_add a b
    | q' + 1 =>
      dsimp only [horizEdgeFun, TotGrp]
      exact ((K.obj p (q' + 1)).zero_add _).symm
  map_neg a := by
    funext p q h
    match q with
    | 0 =>
      dsimp only [horizEdgeFun, TotGrp]
      have hp : n = p := by omega
      subst hp
      exact (η.eta n).map_neg a
    | q' + 1 =>
      dsimp only [horizEdgeFun, TotGrp]
      exact (ab_neg_zero (K.obj p (q' + 1))).symm

private def horizEdgeMap (K : Bicomplex) (C : CochainComplex) (η : HorizAugmentation K C) :
    CochainMap C (totComplex K) where
  f := horizEdgeHom K C η
  comm n c := by
    funext p q h
    match p, q with
    | 0, 0 => omega
    | p' + 1, 0 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, horizEdgeHom, horizEdgeFun]
      have hp : n = p' := by omega
      subst hp
      exact η.comm_dh n c
    | 0, 1 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, horizEdgeHom, horizEdgeFun]
      have hn : n = 0 := by omega
      subst hn
      exact η.dv_eta 0 c
    | p' + 1, 1 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, horizEdgeHom, horizEdgeFun]
      have hp : n = p' + 1 := by omega
      subst hp
      rw [(K.dh p' 1).map_zero, (K.obj (p' + 1) 1).zero_add]
      change signNeg (K.obj (p' + 1) 1) (p' + 1) ((K.dv (p' + 1) 0).toFun ((η.eta (p' + 1)).toFun c)) =
        (K.obj (p' + 1) 1).zero
      rw [η.dv_eta (p' + 1) c, signNeg_zero]
    | 0, q' + 2 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, horizEdgeHom, horizEdgeFun]
      exact (K.dv 0 (q' + 1)).map_zero
    | p' + 1, q' + 2 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, horizEdgeHom, horizEdgeFun]
      rw [(K.dh p' (q' + 2)).map_zero, (K.dv (p' + 1) (q' + 1)).map_zero, signNeg_zero,
          (K.obj (p' + 1) (q' + 2)).zero_add]

private theorem singleCell_ne_q (K : Bicomplex) (m p0 q0 : Nat) (h0 : p0 + q0 = m)
    (u : (K.obj p0 q0).Carrier) (p q : Nat) (h : p + q = m) (hne : q ≠ q0) :
    singleCell K m p0 q0 h0 u p q h = (K.obj p q).zero := by
  dsimp only [singleCell]
  by_cases hp : p = p0
  · rw [dif_pos hp, dif_neg hne]
  · rw [dif_neg hp]

/-- Clearing lemma for exact columns: any `w ∈ Tot^n(K)` whose `D_{tot}(w)` vanishes for `q ≥ 1`
is cohomologous to some `w' ∈ Tot^n(K)` supported only at `q = 0`. -/
private theorem clear_cols (K : Bicomplex) (C : CochainComplex) (η : HorizAugmentation K C)
    (hcols : HasExactColumns K C η) (n : Nat) :
    ∀ (r : Nat) (w : TotCarrier K n),
      (∀ p q (h : p + q = n + 1), 1 ≤ q → totDiffFun K n w p q h = (K.obj p q).zero) →
      (∀ p q (h : p + q = n), r < q → w p q h = (K.obj p q).zero) →
      ∃ w' : TotCarrier K n,
        Cohomologous (totComplex K) n w' w ∧
        totDiffFun K n w' = totDiffFun K n w ∧
        ∀ p q (h : p + q = n), 1 ≤ q → w' p q h = (K.obj p q).zero := by
  intro r
  induction r with
  | zero =>
    intro w _ hsupp
    exact ⟨w, cohomologous_refl (totComplex K) n w, rfl, fun p q h hq => hsupp p q h hq⟩
  | succ r' ih =>
    intro w hdw hsupp
    by_cases hrn : r' + 1 ≤ n
    · let p0 := n - (r' + 1)
      have hp0 : p0 + (r' + 1) = n := by omega
      have hdv0 : (K.dv p0 (r' + 1)).toFun (w p0 (r' + 1) hp0) = (K.obj p0 (r' + 2)).zero := by
        have hgen : ∀ (p0' : Nat) (hp0' : p0' + (r' + 1) = n),
            (K.dv p0' (r' + 1)).toFun (w p0' (r' + 1) hp0') = (K.obj p0' (r' + 2)).zero := by
          intro p0' hp0'
          have hstep := hdw p0' (r' + 2) (by omega) (by omega)
          cases p0' with
          | zero => exact hstep
          | succ p' =>
            dsimp only [totDiffFun] at hstep
            have hw0 : w p' (r' + 2) (by omega) = (K.obj p' (r' + 2)).zero :=
              hsupp p' (r' + 2) (by omega) (by omega)
            rw [hw0, (K.dh p' (r' + 2)).map_zero, (K.obj (p' + 1) (r' + 2)).zero_add] at hstep
            have hinv := congrArg (signNeg (K.obj (p' + 1) (r' + 2)) (p' + 1)) hstep
            rw [signNeg_invol, signNeg_zero] at hinv
            exact hinv
        exact hgen p0 hp0
      obtain ⟨u0, hu0⟩ := (hcols.2.2 p0 r' (w p0 (r' + 1) hp0)).mp hdv0
      let u := signNeg (K.obj p0 r') p0 u0
      have hu : signNeg (K.obj p0 (r' + 1)) p0 ((K.dv p0 r').toFun u) = w p0 (r' + 1) hp0 := by
        dsimp only [u]
        rw [map_signNeg, signNeg_invol]
        exact hu0
      cases n with
      | zero => omega
      | succ m =>
        let v : (TotGrp K m).Carrier := singleCell K m p0 r' (by omega) u
        let dv : (TotGrp K (m + 1)).Carrier := totDiffFun K m v
        let w1 : (TotGrp K (m + 1)).Carrier := (TotGrp K (m + 1)).add w ((TotGrp K (m + 1)).neg dv)
        have hdw1 : totDiffFun K (m + 1) w1 = totDiffFun K (m + 1) w :=
          totDiffFun_sub_d K m w v
        have hsupp1 : ∀ p q (h : p + q = m + 1), r' < q → w1 p q h = (K.obj p q).zero := by
          intro p q h hq
          by_cases hqeq : q = r' + 1
          · subst hqeq
            have hpeq : p = p0 := by omega
            subst hpeq
            have hdv_eq : dv p0 (r' + 1) h = w p0 (r' + 1) hp0 := by
              have hgen : ∀ (p0' : Nat) (hp0' : p0' + (r' + 1) = m + 1)
                  (u' : (K.obj p0' r').Carrier)
                  (hu' : signNeg (K.obj p0' (r' + 1)) p0' ((K.dv p0' r').toFun u') = w p0' (r' + 1) hp0'),
                  totDiffFun K m (singleCell K m p0' r' (by omega) u') p0' (r' + 1) hp0' = w p0' (r' + 1) hp0' := by
                intro p0' hp0' u' hu'
                cases p0' with
                | zero =>
                  dsimp only [totDiffFun]
                  rw [singleCell_self]
                  simpa [signNeg] using hu'
                | succ p' =>
                  dsimp only [totDiffFun]
                  rw [singleCell_self, singleCell_ne_q K m (p' + 1) r' (by omega) u' p' (r' + 1) (by omega) (by omega),
                      (K.dh p' (r' + 1)).map_zero, (K.obj (p' + 1) (r' + 1)).zero_add]
                  exact hu'
              exact hgen p0 hp0 u hu
            dsimp only [w1, TotGrp]
            rw [hdv_eq]
            exact ab_add_neg_cancel (K.obj p0 (r' + 1)) _
          · have hqbig : r' + 1 < q := by omega
            have hw0 : w p q h = (K.obj p q).zero := hsupp p q h hqbig
            have hdv0 : dv p q h = (K.obj p q).zero := by
              match p, q with
              | _, 0 => omega
              | 0, q' + 1 =>
                dsimp only [dv, totDiffFun, v]
                rw [singleCell_ne_q K m p0 r' (by omega) u 0 q' (by omega) (by omega), (K.dv 0 q').map_zero]
              | p' + 1, q' + 1 =>
                dsimp only [dv, totDiffFun, v]
                rw [singleCell_ne_q K m p0 r' (by omega) u p' (q' + 1) (by omega) (by omega),
                    singleCell_ne_q K m p0 r' (by omega) u (p' + 1) q' (by omega) (by omega),
                    (K.dh p' (q' + 1)).map_zero, (K.dv (p' + 1) q').map_zero, signNeg_zero,
                    (K.obj (p' + 1) (q' + 1)).zero_add]
            dsimp only [w1, TotGrp]
            rw [hw0, hdv0, ab_neg_zero, (K.obj p q).zero_add]
        obtain ⟨w', hcoh', hdw', hsupp'⟩ := ih w1 (by rw [hdw1]; exact hdw) hsupp1
        refine ⟨w', ?_, by rw [hdw', hdw1], hsupp'⟩
        obtain ⟨v', hv'⟩ := hcoh'
        dsimp only [totComplex] at v' hv' ⊢
        refine ⟨(TotGrp K m).add v' ((TotGrp K m).neg v), ?_⟩
        rw [(totDiffHom K m).map_add, (totDiffHom K m).map_neg, hv']
        exact ab_sub_sub_cancel (TotGrp K (m + 1)) w' w dv
    · exact ih w hdw (fun p q h hq => hsupp p q h (by omega))

private theorem horizEdge_quasiIso (K : Bicomplex) (C : CochainComplex) (η : HorizAugmentation K C)
    (hcols : HasExactColumns K C η) : IsQuasiIso (horizEdgeMap K C η) := by
  intro n
  constructor
  · intro c hc hcob
    cases n with
    | zero =>
      have h0 : horizEdgeFun K C η 0 c 0 0 rfl = (K.obj 0 0).zero := congrFun (congrFun (congrFun hcob 0) 0) rfl
      dsimp only [horizEdgeFun] at h0
      exact hcols.1 0 c (C.obj 0).zero (by rw [(η.eta 0).map_zero]; exact h0)
    | succ m =>
      obtain ⟨w, hw⟩ := hcob
      have hdw : ∀ p q (h : p + q = m + 1), 1 ≤ q → totDiffFun K m w p q h = (K.obj p q).zero := by
        intro p q h hq
        have hstep := congrFun (congrFun (congrFun hw p) q) h
        cases q with
        | zero => omega
        | succ q' => exact hstep
      obtain ⟨w', _, hdw', hsupp'⟩ := clear_cols K C η hcols m m w hdw (fun p q h hq => by omega)
      have hdv0 : (K.dv m 0).toFun (w' m 0 (by omega)) = (K.obj m 1).zero := by
        have hstep := hdw m 1 (by omega) (by omega)
        rw [← hdw'] at hstep
        cases m with
        | zero => exact hstep
        | succ m' =>
          dsimp only [totDiffFun] at hstep
          rw [hsupp' m' 1 (by omega) (by omega), (K.dh m' 1).map_zero,
              (K.obj (m' + 1) 1).zero_add] at hstep
          have hinv := congrArg (signNeg (K.obj (m' + 1) 1) (m' + 1)) hstep
          rw [signNeg_invol, signNeg_zero] at hinv
          exact hinv
      obtain ⟨b, hb⟩ := (hcols.2.1 m (w' m 0 (by omega))).mp hdv0
      refine ⟨b, ?_⟩
      have h0 : totDiffFun K m w' (m + 1) 0 (by omega) = (η.eta (m + 1)).toFun c := by
        rw [hdw']
        exact congrFun (congrFun (congrFun hw (m + 1)) 0) (by omega)
      dsimp only [totDiffFun] at h0
      rw [← hb, η.comm_dh m b] at h0
      exact hcols.1 (m + 1) ((C.d m).toFun b) c h0
  · intro y hy
    have hdy : ∀ p q (h : p + q = n + 1), 1 ≤ q → totDiffFun K n y p q h = (K.obj p q).zero := by
      intro p q h _
      exact congrFun (congrFun (congrFun hy p) q) h
    obtain ⟨y', hcoh, hdy', hsupp⟩ := clear_cols K C η hcols n n y hdy (fun p q h hq => by omega)
    have hdv0 : (K.dv n 0).toFun (y' n 0 (by omega)) = (K.obj n 1).zero := by
      have hstep := hdy n 1 (by omega) (by omega)
      rw [← hdy'] at hstep
      cases n with
      | zero => exact hstep
      | succ m =>
        dsimp only [totDiffFun] at hstep
        rw [hsupp m 1 (by omega) (by omega), (K.dh m 1).map_zero,
            (K.obj (m + 1) 1).zero_add] at hstep
        have hinv := congrArg (signNeg (K.obj (m + 1) 1) (m + 1)) hstep
        rw [signNeg_invol, signNeg_zero] at hinv
        exact hinv
    obtain ⟨c, hc⟩ := (hcols.2.1 n (y' n 0 (by omega))).mp hdv0
    have hcoc : IsCocycle C n c := by
      have h0 : totDiffFun K n y' (n + 1) 0 (by omega) = (K.obj (n + 1) 0).zero := by
        rw [hdy']
        exact congrFun (congrFun (congrFun hy (n + 1)) 0) (by omega)
      dsimp only [totDiffFun] at h0
      rw [← hc, η.comm_dh n c] at h0
      exact hcols.1 (n + 1) ((C.d n).toFun c) (C.obj (n + 1)).zero (by rw [h0, (η.eta (n + 1)).map_zero])
    have hphi : ((horizEdgeMap K C η).f n).toFun c = y' := by
      funext p q h
      cases q with
      | zero =>
        dsimp only [horizEdgeMap, horizEdgeHom, horizEdgeFun]
        have hp : n = p := by omega
        subst hp
        exact hc
      | succ q' =>
        dsimp only [horizEdgeMap, horizEdgeHom, horizEdgeFun]
        exact (hsupp p (q' + 1) h (by omega)).symm
    refine ⟨c, hcoc, ?_⟩
    rw [hphi]
    exact hcoh

/-! ### Part 4: Concrete Non-Vacuity Witness with `H^1 ≅ ℤ ≠ 0` -/

private def abIdHom (G : AbGrp) : AbHom G G where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private def witnessObj : Nat → Nat → AbGrp
  | 0, 0 => ZGrp
  | 0, 1 => ZGrp
  | 1, 0 => ZGrp
  | _, _ => ZeroGrp

private def witnessBicomplex : Bicomplex where
  obj := witnessObj
  dh
    | 0, 0 => abIdHom ZGrp
    | p, q => abZeroHom (witnessObj p q) (witnessObj (p + 1) q)
  dv
    | 0, 0 => abIdHom ZGrp
    | p, q => abZeroHom (witnessObj p q) (witnessObj p (q + 1))
  dh_sq p q x := by cases p <;> cases q <;> rfl
  dv_sq p q x := by cases p <;> cases q <;> rfl
  comm p q x := by cases p <;> cases q <;> rfl

private def witnessVertAug : VertAugmentation witnessBicomplex (EMComplex ZGrp 1) where
  eps
    | 1 => abIdHom ZGrp
    | q => abZeroHom ((EMComplex ZGrp 1).obj q) (witnessObj 0 q)
  dh_eps q a := by
    match q with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  comm_dv q a := by
    match q with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

private def witnessHorizAug : HorizAugmentation witnessBicomplex (EMComplex ZGrp 1) where
  eta
    | 1 => abIdHom ZGrp
    | p => abZeroHom ((EMComplex ZGrp 1).obj p) (witnessObj p 0)
  dv_eta p c := by
    match p with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  comm_dh p c := by
    match p with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

private theorem part4_witness :
    ∃ (K : Bicomplex) (ε : VertAugmentation K (EMComplex ZGrp 1))
      (η : HorizAugmentation K (EMComplex ZGrp 1))
      (z : ((EMComplex ZGrp 1).obj 1).Carrier),
      HasExactRows K (EMComplex ZGrp 1) ε ∧
      HasExactColumns K (EMComplex ZGrp 1) η ∧
      IsCocycle (EMComplex ZGrp 1) 1 z ∧
      ¬ IsCoboundary (EMComplex ZGrp 1) 1 z := by
  refine ⟨witnessBicomplex, witnessVertAug, witnessHorizAug, (1 : Int), ?_, ?_, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro q a b hab
      match q with
      | 0 => cases a; cases b; rfl
      | 1 => exact hab
      | _ + 2 => cases a; cases b; rfl
    · intro q b
      match q with
      | 0 => exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
      | 1 => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
      | _ + 2 => exact ⟨fun _ => ⟨(), by cases b; rfl⟩, fun _ => rfl⟩
    · intro p q b
      match p, q with
      | 0, 0 => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
      | 0, 1 => exact ⟨fun _ => ⟨(0 : Int), by cases b; rfl⟩, fun _ => rfl⟩
      | 0, _ + 2 => exact ⟨fun _ => ⟨(), by cases b; rfl⟩, fun _ => rfl⟩
      | 1, 0 => exact ⟨fun _ => ⟨(0 : Int), by cases b; rfl⟩, fun _ => rfl⟩
      | 1, _ + 1 => exact ⟨fun _ => ⟨(), by cases b; rfl⟩, fun _ => rfl⟩
      | _ + 2, _ => exact ⟨fun _ => ⟨(), by cases b; rfl⟩, fun _ => rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro p a b hab
      match p with
      | 0 => cases a; cases b; rfl
      | 1 => exact hab
      | _ + 2 => cases a; cases b; rfl
    · intro p b
      match p with
      | 0 => exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
      | 1 => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
      | _ + 2 => exact ⟨fun _ => ⟨(), by cases b; rfl⟩, fun _ => rfl⟩
    · intro p q b
      match p, q with
      | 0, 0 => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
      | 1, 0 => exact ⟨fun _ => ⟨(0 : Int), by cases b; rfl⟩, fun _ => rfl⟩
      | _ + 2, 0 => exact ⟨fun _ => ⟨(), by cases b; rfl⟩, fun _ => rfl⟩
      | 0, 1 => exact ⟨fun _ => ⟨(0 : Int), by cases b; rfl⟩, fun _ => rfl⟩
      | 1, 1 => exact ⟨fun _ => ⟨(), by cases b; rfl⟩, fun _ => rfl⟩
      | _ + 2, 1 => exact ⟨fun _ => ⟨(), by cases b; rfl⟩, fun _ => rfl⟩
      | 0, _ + 2 => exact ⟨fun _ => ⟨(), by cases b; rfl⟩, fun _ => rfl⟩
      | 1, _ + 2 => exact ⟨fun _ => ⟨(), by cases b; rfl⟩, fun _ => rfl⟩
      | _ + 2, _ + 2 => exact ⟨fun _ => ⟨(), by cases b; rfl⟩, fun _ => rfl⟩
  · rintro ⟨_, hy⟩
    simp [EMComplex, abZeroHom, ZGrp] at hy

end OMA.S_mo_438172

theorem OMA.solution : type_of% @OMA.S_mo_438172.main :=
  ⟨⟨fun K => ⟨OMA.S_mo_438172.totComplex K, OMA.S_mo_438172.isTotComplex_totComplex K⟩,
    fun K A ε hrows =>
      ⟨OMA.S_mo_438172.totComplex K, OMA.S_mo_438172.vertEdgeMap K A ε,
       OMA.S_mo_438172.isTotComplex_totComplex K, OMA.S_mo_438172.vertEdge_quasiIso K A ε hrows⟩,
    OMA.S_mo_438172.part1_mayer_vietoris⟩,
   OMA.S_mo_438172.part2_em,
   fun K A C ε η hrows hcols =>
     ⟨OMA.S_mo_438172.totComplex K,
      OMA.S_mo_438172.vertEdgeMap K A ε,
      OMA.S_mo_438172.horizEdgeMap K C η,
      OMA.S_mo_438172.isTotComplex_totComplex K,
      OMA.S_mo_438172.vertEdge_quasiIso K A ε hrows,
      OMA.S_mo_438172.horizEdge_quasiIso K C η hcols⟩,
   OMA.S_mo_438172.part4_witness⟩
