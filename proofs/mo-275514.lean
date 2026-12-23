import OMAStatements.S_mo_275514

open OMA.S_mo_275514

namespace OMA.P_mo_275514

theorem boolA (a b c : Bool) (h : xor a (xor b c) = false) : b = xor a c := by
  revert h; cases a <;> cases b <;> cases c <;> decide

theorem boolB (a b c d : Bool) (h : xor a b = xor c d) : xor (xor c b) (xor d a) = false := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem boolC (c c' bij bjk bik : Bool) (h : xor (xor bij bjk) c = xor c' bik) :
    xor c c' = xor (xor bjk bik) bij := by
  revert h; cases c <;> cases c' <;> cases bij <;> cases bjk <;> cases bik <;> decide

theorem boolD (a b c : Bool) : xor (xor a b) (xor (xor b c) a) = c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem boolE (a b w c : Bool) (h : xor (xor a b) w = c) : w = xor (xor b c) a := by
  revert h; cases a <;> cases b <;> cases w <;> cases c <;> decide

theorem g_mul_inv (G : Grp) (a : G.Carrier) : G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.inv a) = G.one := G.inv_mul_cancel _
  calc G.mul a (G.inv a) = G.mul G.one (G.mul a (G.inv a)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by rw [h1]
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.mul (G.inv a) a) (G.inv a)) := by
        rw [G.mul_assoc (G.inv (G.inv a)) (G.inv a) (G.mul a (G.inv a)),
          ← G.mul_assoc (G.inv a) a (G.inv a)]
    _ = G.mul (G.inv (G.inv a)) (G.inv a) := by rw [G.inv_mul_cancel, G.one_mul]
    _ = G.one := h1

theorem g_mul_one (G : Grp) (a : G.Carrier) : G.mul a G.one = a := by
  rw [← G.inv_mul_cancel a, ← G.mul_assoc, g_mul_inv, G.one_mul]

theorem g_cancel_left (G : Grp) {a b c : G.Carrier} (h : G.mul a b = G.mul a c) : b = c := by
  have := congrArg (G.mul (G.inv a)) h
  simp only [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at this
  exact this

theorem g_cancel_right (G : Grp) {a b c : G.Carrier} (h : G.mul b a = G.mul c a) : b = c := by
  have := congrArg (fun x => G.mul x (G.inv a)) h
  simp only [G.mul_assoc, g_mul_inv, g_mul_one] at this
  exact this

theorem conj_mul (G : Grp) (a b c d e : G.Carrier) :
    G.mul (G.mul a (G.mul b (G.inv c))) (G.mul c (G.mul d e)) = G.mul a (G.mul (G.mul b d) e) := by
  simp only [G.mul_assoc]
  rw [← G.mul_assoc (G.inv c) c, G.inv_mul_cancel, G.one_mul]

theorem hom_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  apply g_cancel_left H (a := f.toFun G.one)
  rw [← f.map_mul, G.one_mul, g_mul_one]

theorem hom_inv {G H : Grp} (f : GrpHom G H) (a : G.Carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply g_cancel_right H (a := f.toFun a)
  rw [← f.map_mul, G.inv_mul_cancel, H.inv_mul_cancel, hom_one]

theorem iota_xor {H E : Grp} (ext : CentralExt H E) (a b : Bool) :
    ext.iota.toFun (xor a b) = E.mul (ext.iota.toFun a) (ext.iota.toFun b) :=
  ext.iota.map_mul a b

theorem iota_mul_iota {H E : Grp} (ext : CentralExt H E) (a b : Bool) (x : E.Carrier) :
    E.mul (ext.iota.toFun a) (E.mul (ext.iota.toFun b) x) =
      E.mul (ext.iota.toFun (xor a b)) x := by
  rw [← E.mul_assoc, ← iota_xor ext]

theorem iota_comm {H E : Grp} (ext : CentralExt H E) (a : Bool) (x y : E.Carrier) :
    E.mul x (E.mul (ext.iota.toFun a) y) = E.mul (ext.iota.toFun a) (E.mul x y) := by
  rw [← E.mul_assoc x, ← ext.central a x, E.mul_assoc]

theorem iota_pair {H E : Grp} (ext : CentralExt H E) (a b : Bool) (x y : E.Carrier) :
    E.mul (E.mul (ext.iota.toFun a) x) (E.mul (ext.iota.toFun b) y) =
      E.mul (ext.iota.toFun (xor a b)) (E.mul x y) := by
  rw [E.mul_assoc, iota_comm ext, iota_mul_iota ext]

theorem iota_cancel {H E : Grp} (ext : CentralExt H E) {a b : Bool} {x : E.Carrier}
    (h : E.mul (ext.iota.toFun a) x = E.mul (ext.iota.toFun b) x) : a = b :=
  ext.iota_inj a b (g_cancel_right E h)

theorem pi_iota {H E : Grp} (ext : CentralExt H E) (z : Bool) :
    ext.pi.toFun (ext.iota.toFun z) = H.one :=
  (ext.exact _).2 ⟨z, rfl⟩

theorem lift_diff {H E : Grp} (ext : CentralExt H E) {e e' : E.Carrier}
    (h : ext.pi.toFun e = ext.pi.toFun e') : ∃ z, e' = E.mul (ext.iota.toFun z) e := by
  obtain ⟨z, hz⟩ := (ext.exact (E.mul e' (E.inv e))).1 (by
    rw [ext.pi.map_mul, hom_inv, h, g_mul_inv])
  exact ⟨z, by rw [hz, E.mul_assoc, E.inv_mul_cancel, g_mul_one]⟩

theorem obs_cocycle {H E : Grp} (ext : CentralExt H E) (U : Cover) (g : CechCocycle U H)
    (gt : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U)
    (hc : IsLiftObstruction ext U g gt c) : IsCech2Cocycle U c := by
  intro i j k l h
  obtain ⟨hjkl, hikl, hijl, hijk⟩ := U.ov4_sub i j k l h
  have hij := (U.ov3_sub i j k hijk).1
  have hjk := (U.ov3_sub i j k hijk).2.1
  have hik := (U.ov3_sub i j k hijk).2.2
  have hkl := (U.ov3_sub i k l hikl).2.1
  have hil := (U.ov3_sub i k l hikl).2.2
  have hjl := (U.ov3_sub j k l hjkl).2.2
  have e1 : E.mul (gt i j hij) (gt j k hjk) =
      E.mul (ext.iota.toFun (c i j k hijk)) (gt i k hik) := hc.2 i j k hijk
  have e2 : E.mul (gt i k hik) (gt k l hkl) =
      E.mul (ext.iota.toFun (c i k l hikl)) (gt i l hil) := hc.2 i k l hikl
  have e3 : E.mul (gt j k hjk) (gt k l hkl) =
      E.mul (ext.iota.toFun (c j k l hjkl)) (gt j l hjl) := hc.2 j k l hjkl
  have e4 : E.mul (gt i j hij) (gt j l hjl) =
      E.mul (ext.iota.toFun (c i j l hijl)) (gt i l hil) := hc.2 i j l hijl
  have A : E.mul (E.mul (gt i j hij) (gt j k hjk)) (gt k l hkl) =
      E.mul (ext.iota.toFun (xor (c i j k hijk) (c i k l hikl))) (gt i l hil) := by
    rw [e1, E.mul_assoc, e2, iota_mul_iota ext]
  have B : E.mul (E.mul (gt i j hij) (gt j k hjk)) (gt k l hkl) =
      E.mul (ext.iota.toFun (xor (c j k l hjkl) (c i j l hijl))) (gt i l hil) := by
    rw [E.mul_assoc, e3, iota_comm ext, e4, iota_mul_iota ext]
  exact boolB _ _ _ _ (iota_cancel ext (A.symm.trans B))

theorem lift_indep {H E : Grp} (ext : CentralExt H E) (U : Cover) (g : CechCocycle U H)
    (gt gt' : ∀ i j, U.ov2 i j → E.Carrier) (c c' : Cech2Cochain U)
    (hc : IsLiftObstruction ext U g gt c) (hc' : IsLiftObstruction ext U g gt' c') :
    Cech2Cohomologous U c c' := by
  have hd : ∀ i j (hij : U.ov2 i j), ∃ z, gt' i j hij = E.mul (ext.iota.toFun z) (gt i j hij) :=
    fun i j hij => lift_diff ext (by rw [hc.1, hc'.1])
  obtain ⟨β, hβ⟩ : ∃ β : ∀ i j, U.ov2 i j → Bool, ∀ i j (hij : U.ov2 i j),
      gt' i j hij = E.mul (ext.iota.toFun (β i j hij)) (gt i j hij) :=
    ⟨fun i j hij => Classical.choose (hd i j hij), fun i j hij => Classical.choose_spec (hd i j hij)⟩
  refine ⟨β, fun i j k h => ?_⟩
  have hij := (U.ov3_sub i j k h).1
  have hjk := (U.ov3_sub i j k h).2.1
  have hik := (U.ov3_sub i j k h).2.2
  have e1 : E.mul (gt i j hij) (gt j k hjk) =
      E.mul (ext.iota.toFun (c i j k h)) (gt i k hik) := hc.2 i j k h
  have e2 : E.mul (gt' i j hij) (gt' j k hjk) =
      E.mul (ext.iota.toFun (c' i j k h)) (gt' i k hik) := hc'.2 i j k h
  rw [hβ i j hij, hβ j k hjk, hβ i k hik, iota_pair ext, e1, iota_mul_iota ext,
    iota_mul_iota ext] at e2
  exact boolC (c i j k h) (c' i j k h) (β i j hij) (β j k hjk) (β i k hik) (iota_cancel ext e2)

theorem gauge_lift {H E : Grp} (ext : CentralExt H E) (U : Cover) (g g' : CechCocycle U H)
    (gt : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U)
    (hc : IsLiftObstruction ext U g gt c) (hg : GaugeEquiv U H g g') :
    ∃ gt2 : ∀ i j, U.ov2 i j → E.Carrier, IsLiftObstruction ext U g' gt2 c := by
  obtain ⟨hgauge, hh⟩ := hg
  obtain ⟨hhat, hhat_spec⟩ : ∃ hhat : U.Idx → E.Carrier, ∀ i, ext.pi.toFun (hhat i) = hgauge i :=
    ⟨fun i => Classical.choose (ext.pi_surj (hgauge i)),
     fun i => Classical.choose_spec (ext.pi_surj (hgauge i))⟩
  refine ⟨fun i j hij => E.mul (hhat i) (E.mul (gt i j hij) (E.inv (hhat j))),
    fun i j hij => ?_, fun i j k hijk => ?_⟩
  · show ext.pi.toFun (E.mul (hhat i) (E.mul (gt i j hij) (E.inv (hhat j)))) = g'.val i j hij
    rw [ext.pi.map_mul, ext.pi.map_mul, hom_inv, hhat_spec i, hhat_spec j, hc.1, hh i j hij]
  · show E.mul (E.mul (hhat i) (E.mul (gt i j _) (E.inv (hhat j))))
        (E.mul (hhat j) (E.mul (gt j k _) (E.inv (hhat k)))) =
      E.mul (ext.iota.toFun (c i j k hijk)) (E.mul (hhat i) (E.mul (gt i k _) (E.inv (hhat k))))
    rw [conj_mul, hc.2 i j k hijk, E.mul_assoc, iota_comm ext]

theorem schreier_cocycle {H E : Grp} (ext : CentralExt H E) (s : H.Carrier → E.Carrier)
    (ω : H.Carrier → H.Carrier → Bool) (hs : IsSchreierCocycle ext s ω) :
    IsGrp2Cocycle H ω := by
  intro x y z
  have A : E.mul (E.mul (s x) (s y)) (s z) =
      E.mul (ext.iota.toFun (xor (ω x y) (ω (H.mul x y) z))) (s (H.mul (H.mul x y) z)) := by
    rw [hs.2 x y, E.mul_assoc, hs.2, iota_mul_iota ext]
  have B : E.mul (E.mul (s x) (s y)) (s z) =
      E.mul (ext.iota.toFun (xor (ω y z) (ω x (H.mul y z)))) (s (H.mul (H.mul x y) z)) := by
    rw [E.mul_assoc, hs.2 y z, iota_comm ext, hs.2, iota_mul_iota ext, H.mul_assoc]
  exact boolB _ _ _ _ (iota_cancel ext (A.symm.trans B))

theorem schreier_indep {H E : Grp} (ext : CentralExt H E) (s s' : H.Carrier → E.Carrier)
    (ω ω' : H.Carrier → H.Carrier → Bool) (hs : IsSchreierCocycle ext s ω)
    (hs' : IsSchreierCocycle ext s' ω') : Grp2Cohomologous H ω ω' := by
  have hd : ∀ x, ∃ z, s' x = E.mul (ext.iota.toFun z) (s x) :=
    fun x => lift_diff ext (by rw [hs.1, hs'.1])
  obtain ⟨η, hη⟩ : ∃ η : H.Carrier → Bool, ∀ x, s' x = E.mul (ext.iota.toFun (η x)) (s x) :=
    ⟨fun x => Classical.choose (hd x), fun x => Classical.choose_spec (hd x)⟩
  refine ⟨η, fun x y => ?_⟩
  have e2 := hs'.2 x y
  rw [hη x, hη y, hη (H.mul x y), iota_pair ext, hs.2 x y, iota_mul_iota ext,
    iota_mul_iota ext] at e2
  exact boolC (ω x y) (ω' x y) (η x) (η y) (η (H.mul x y)) (iota_cancel ext e2)

def q8iotaFun : Bool → Q8
  | false => Q8.p1
  | true => Q8.m1

def q8piFun : Q8 → Bool × Bool
  | Q8.p1 => (false, false)
  | Q8.m1 => (false, false)
  | Q8.pi => (true, false)
  | Q8.mi => (true, false)
  | Q8.pj => (false, true)
  | Q8.mj => (false, true)
  | Q8.pk => (true, true)
  | Q8.mk => (true, true)

def q8sec : Bool × Bool → Q8
  | (false, false) => Q8.p1
  | (true, false) => Q8.pi
  | (false, true) => Q8.pj
  | (true, true) => Q8.pk

def q8iota : GrpHom Z2Grp Q8Grp where
  toFun := q8iotaFun
  map_mul := by intro x y; cases x <;> cases y <;> rfl

def q8pi : GrpHom Q8Grp V4Grp where
  toFun := q8piFun
  map_mul := by intro x y; cases x <;> cases y <;> rfl

def q8ext : CentralExt V4Grp Q8Grp where
  iota := q8iota
  pi := q8pi
  iota_inj := by
    intro a b h
    cases a <;> cases b
    all_goals first | rfl | cases h
  pi_surj := by
    intro h
    obtain ⟨a, b⟩ := h
    cases a <;> cases b
    all_goals first
      | exact ⟨Q8.p1, rfl⟩ | exact ⟨Q8.pj, rfl⟩ | exact ⟨Q8.pi, rfl⟩ | exact ⟨Q8.pk, rfl⟩
  exact := by
    intro e
    cases e
    all_goals first
      | exact ⟨fun _ => ⟨false, rfl⟩, fun _ => rfl⟩
      | exact ⟨fun _ => ⟨true, rfl⟩, fun _ => rfl⟩
      | exact ⟨fun h => (by cases h), fun hex => (by obtain ⟨z, hz⟩ := hex; cases z <;> cases hz)⟩
  central := by intro z e; cases z <;> cases e <;> rfl

end OMA.P_mo_275514

open OMA.P_mo_275514

theorem OMA.solution : type_of% @OMA.S_mo_275514.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- Part 1
  · rintro G det ⟨r, hr⟩ U g
    have hm : ∀ x y, det.toFun (G.mul x y) = xor (det.toFun x) (det.toFun y) := det.map_mul
    have hinv : ∀ x, det.toFun (G.inv x) = det.toFun x := fun x => hom_inv det x
    have hone : det.toFun G.one = false := hom_one det
    refine ⟨?_, ?_, ?_⟩
    · intro i j k h
      show xor (det.toFun (g.val i j _)) (det.toFun (g.val j k _)) = det.toFun (g.val i k _)
      rw [← g.cocycle i j k h, hm]
    · rintro ⟨g', ⟨hg, hh⟩, hdet⟩
      refine ⟨fun i => det.toFun (hg i), fun i j hij => ?_⟩
      have := hdet i j hij
      rw [hh i j hij, hm, hm, hinv] at this
      exact boolA _ _ _ this
    · rintro ⟨lam, hlam⟩
      obtain ⟨hs, hds⟩ : ∃ hs : U.Idx → G.Carrier, ∀ i, det.toFun (hs i) = lam i :=
        ⟨fun i => if lam i then r else G.one, fun i => by
          show det.toFun (if lam i then r else G.one) = lam i
          by_cases hli : lam i = true
          · rw [if_pos hli, hr, hli]
          · rw [if_neg hli, hone]
            cases h' : lam i
            · rfl
            · exact absurd h' hli⟩
      refine ⟨⟨fun i j hij => G.mul (hs i) (G.mul (g.val i j hij) (G.inv (hs j))), ?_⟩,
        ⟨hs, fun i j hij => rfl⟩, ?_⟩
      · intro i j k h
        show G.mul (G.mul (hs i) (G.mul (g.val i j _) (G.inv (hs j))))
            (G.mul (hs j) (G.mul (g.val j k _) (G.inv (hs k)))) =
          G.mul (hs i) (G.mul (g.val i k _) (G.inv (hs k)))
        rw [conj_mul, g.cocycle i j k h]
      · intro i j hij
        have hl : det.toFun (g.val i j hij) = xor (lam i) (lam j) := hlam i j hij
        show det.toFun (G.mul (hs i) (G.mul (g.val i j hij) (G.inv (hs j)))) = false
        rw [hm, hm, hinv, hds, hds, hl]
        cases lam i <;> cases lam j <;> rfl
  -- Moebius
  · rintro ⟨lam, h⟩
    have h01 : false = xor (lam (0 : Fin 3)) (lam (1 : Fin 3)) := h (0 : Fin 3) (1 : Fin 3) trivial
    have h12 : false = xor (lam (1 : Fin 3)) (lam (2 : Fin 3)) := h (1 : Fin 3) (2 : Fin 3) trivial
    have h02 : true = xor (lam (0 : Fin 3)) (lam (2 : Fin 3)) := h (0 : Fin 3) (2 : Fin 3) trivial
    revert h01 h12 h02
    generalize lam (0 : Fin 3) = a
    generalize lam (1 : Fin 3) = b
    generalize lam (2 : Fin 3) = c
    cases a <;> cases b <;> cases c <;> decide
  -- Part 2
  · intro H E ext U g gt c hc
    refine ⟨obs_cocycle ext U g gt c hc,
      fun gt' c' hc' => lift_indep ext U g gt gt' c c' hc hc', ?_, ⟨?_, ?_⟩, ?_⟩
    · intro g' gt' c' hg hc'
      obtain ⟨gt2, hgt2⟩ := gauge_lift ext U g g' gt c hc hg
      exact lift_indep ext U g' gt2 gt' c c' hgt2 hc'
    · rintro ⟨gh, hgh⟩
      have hι0 : ext.iota.toFun false = E.one := hom_one ext.iota
      have h0 : IsLiftObstruction ext U g gh.val (fun _ _ _ _ => false) :=
        ⟨hgh, fun i j k h => by
          show _ = E.mul (ext.iota.toFun false) _
          rw [hι0, E.one_mul, gh.cocycle i j k h]⟩
      obtain ⟨β, hβ⟩ := lift_indep ext U g gt gh.val c _ hc h0
      exact ⟨β, fun i j k h => (Bool.xor_false (c i j k h)).symm.trans (hβ i j k h)⟩
    · rintro ⟨β, hβ⟩
      refine ⟨⟨fun i j hij => E.mul (ext.iota.toFun (β i j hij)) (gt i j hij),
        fun i j k h => ?_⟩, fun i j hij => ?_⟩
      · have hij := (U.ov3_sub i j k h).1
        have hjk := (U.ov3_sub i j k h).2.1
        have hik := (U.ov3_sub i j k h).2.2
        show E.mul (E.mul (ext.iota.toFun (β i j hij)) (gt i j hij))
            (E.mul (ext.iota.toFun (β j k hjk)) (gt j k hjk)) =
          E.mul (ext.iota.toFun (β i k hik)) (gt i k hik)
        have e1 : E.mul (gt i j hij) (gt j k hjk) =
            E.mul (ext.iota.toFun (c i j k h)) (gt i k hik) := hc.2 i j k h
        rw [iota_pair ext, e1, iota_mul_iota ext, hβ i j k h]
        congr 2
        exact boolD (β i j hij) (β j k hjk) (β i k hik)
      · show ext.pi.toFun (E.mul (ext.iota.toFun (β i j hij)) (gt i j hij)) = g.val i j hij
        rw [ext.pi.map_mul, pi_iota ext, H.one_mul, hc.1]
    · intro V φ
      exact ⟨fun i j hij => hc.1 _ _ _, fun i j k h => hc.2 _ _ _ _⟩
  -- Part 3
  · intro H E ext s ω hs
    refine ⟨schreier_cocycle ext s ω hs,
      fun s' ω' hs' => schreier_indep ext s s' ω ω' hs hs', ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨σ, hσ⟩
      have hd : ∀ x, ∃ z, σ.toFun x = E.mul (ext.iota.toFun z) (s x) :=
        fun x => lift_diff ext (by rw [hs.1, hσ])
      obtain ⟨η, hη⟩ : ∃ η : H.Carrier → Bool, ∀ x, σ.toFun x = E.mul (ext.iota.toFun (η x)) (s x) :=
        ⟨fun x => Classical.choose (hd x), fun x => Classical.choose_spec (hd x)⟩
      refine ⟨η, fun x y => ?_⟩
      have e := σ.map_mul x y
      rw [hη x, hη y, hη (H.mul x y), iota_pair ext, hs.2 x y, iota_mul_iota ext] at e
      exact boolE (η x) (η y) (ω x y) (η (H.mul x y)) (iota_cancel ext e).symm
    · rintro ⟨η, hη⟩
      refine ⟨⟨fun x => E.mul (ext.iota.toFun (η x)) (s x), fun x y => ?_⟩, fun x => ?_⟩
      · show E.mul (ext.iota.toFun (η (H.mul x y))) (s (H.mul x y)) =
          E.mul (E.mul (ext.iota.toFun (η x)) (s x)) (E.mul (ext.iota.toFun (η y)) (s y))
        rw [iota_pair ext, hs.2 x y, iota_mul_iota ext, hη x y]
        congr 2
        exact (boolD (η x) (η y) (η (H.mul x y))).symm
      · show ext.pi.toFun (E.mul (ext.iota.toFun (η x)) (s x)) = x
        rw [ext.pi.map_mul, pi_iota ext, H.one_mul, hs.1]
    · intro U g
      refine ⟨fun i j hij => hs.1 _, fun i j k h => ?_⟩
      show E.mul (s (g.val i j _)) (s (g.val j k _)) =
        E.mul (ext.iota.toFun (ω (g.val i j _) (g.val j k _))) (s (g.val i k _))
      rw [hs.2, g.cocycle i j k h]
  -- Part 4
  · refine ⟨q8ext, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q a
      rcases a with ⟨_ | _ | _ | n, ha⟩
      all_goals first | (cases q <;> rfl) | (exfalso; omega)
    · rintro ⟨a, b⟩
      cases a <;> cases b <;> decide
    · rintro ⟨a, b⟩
      cases a <;> cases b <;> rfl
    · intro s ω hs
      have h0 : IsSchreierCocycle q8ext q8sec w2Gamma3 :=
        ⟨by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl,
         by rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl⟩
      obtain ⟨η, hη⟩ := schreier_indep q8ext q8sec s w2Gamma3 ω h0 hs
      exact ⟨η, fun x y => (Bool.xor_comm (ω x y) (w2Gamma3 x y)).trans (hη x y)⟩
    · rintro ⟨η, hη⟩
      have h1 : false = xor (xor (η (false, false)) (η (false, false))) (η (false, false)) :=
        hη (false, false) (false, false)
      have h2 : true = xor (xor (η (true, false)) (η (false, false))) (η (true, false)) :=
        hη (true, false) (true, false)
      revert h1 h2
      generalize η (false, false) = a
      generalize η (true, false) = b
      cases a <;> cases b <;> decide
    · intro a b c h
      unfold IsS3InvQuad at h
      revert h
      cases a <;> cases b <;> cases c <;> decide
