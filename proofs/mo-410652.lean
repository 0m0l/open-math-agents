import OMAStatements.S_mo_410652

open OMA.S_mo_410652

namespace OMA_mo_410652_Proof

/-! ### Module & Linear Combination Helpers -/

private theorem add_zero {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem neg_add_self {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem neg_zero {R : CommRingData} (M : ModData R) :
    M.neg M.zero = M.zero := by
  have h := M.add_neg M.zero
  rwa [M.zero_add] at h

private theorem eq_of_add_neg_zero {R : CommRingData} (M : ModData R) {x y : M.Carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := congrArg (fun t => M.add t y) h
  rw [M.add_assoc, neg_add_self, add_zero, M.zero_add] at h1
  exact h1

private theorem neg_add {R : CommRingData} (M : ModData R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have h : M.add (M.add x y) (M.add (M.neg x) (M.neg y)) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
      M.add_neg, add_zero, M.add_neg]
  have h2 := congrArg (fun t => M.add (M.neg (M.add x y)) t) h
  rw [← M.add_assoc, neg_add_self, M.zero_add, add_zero] at h2
  exact h2.symm

private theorem modHom_zero {R : CommRingData} {M N : ModData R} (φ : ModHom M N) :
    φ.toFun M.zero = N.zero := by
  have h1 : N.add (φ.toFun M.zero) (φ.toFun M.zero) = N.add (φ.toFun M.zero) N.zero := by
    rw [← φ.map_add, M.zero_add, add_zero]
  have h2 := congrArg (fun t => N.add (N.neg (φ.toFun M.zero)) t) h1
  rw [← N.add_assoc, ← N.add_assoc, neg_add_self, N.zero_add, N.zero_add] at h2
  exact h2

private theorem modHom_neg {R : CommRingData} {M N : ModData R} (φ : ModHom M N) (x : M.Carrier) :
    φ.toFun (M.neg x) = N.neg (φ.toFun x) := by
  have h1 : N.add (φ.toFun x) (φ.toFun (M.neg x)) = N.zero := by
    rw [← φ.map_add, M.add_neg, modHom_zero]
  have h2 := congrArg (fun t => N.add (N.neg (φ.toFun x)) t) h1
  rw [← N.add_assoc, neg_add_self, N.zero_add, add_zero] at h2
  exact h2

private theorem modHom_finLinComb {R : CommRingData} {M N : ModData R} (φ : ModHom M N) :
    ∀ (n : Nat) (c : Fin n → R.Carrier) (g : Fin n → M.Carrier),
      φ.toFun (finLinComb R M n c g) = finLinComb R N n c (fun i => φ.toFun (g i))
  | 0, _, _ => modHom_zero φ
  | n + 1, c, g => by
    dsimp only [finLinComb]
    rw [φ.map_add, φ.map_smul, modHom_finLinComb φ n]

private theorem finLinComb_append {R : CommRingData} (M : ModData R) :
    ∀ (m n : Nat) (c1 : Fin m → R.Carrier) (c2 : Fin n → R.Carrier)
      (g1 : Fin m → M.Carrier) (g2 : Fin n → M.Carrier),
      M.add (finLinComb R M m c1 g1) (finLinComb R M n c2 g2) =
      finLinComb R M (m + n)
        (fun i => if h : i.val < m then c1 ⟨i.val, h⟩ else c2 ⟨i.val - m, by omega⟩)
        (fun i => if h : i.val < m then g1 ⟨i.val, h⟩ else g2 ⟨i.val - m, by omega⟩)
  | 0, n, _, c2, _, g2 => by
    dsimp only [finLinComb]
    rw [M.zero_add]
    have h0 : 0 + n = n := Nat.zero_add n
    have hfin : ∀ (k : Nat) (hk : k = n) (c : Fin k → R.Carrier) (g : Fin k → M.Carrier),
        (∀ i : Fin k, c i = c2 ⟨i.val, by omega⟩) →
        (∀ i : Fin k, g i = g2 ⟨i.val, by omega⟩) →
        finLinComb R M k c g = finLinComb R M n c2 g2 := by
      intro k hk c g hc hg; subst hk
      congr 1 <;> (funext i; exact (by first | exact hc i | exact hg i))
    exact (hfin (0 + n) h0 _ _ (fun i => by simp) (fun i => by simp)).symm
  | m + 1, n, c1, c2, g1, g2 => by
    have hsucc : (m + 1) + n = (m + n) + 1 := Nat.succ_add m n
    -- Rewrite LHS using `add_assoc` and IH
    dsimp only [finLinComb]
    rw [M.add_assoc, finLinComb_append M m n (fun i => c1 i.succ) c2 (fun i => g1 i.succ) g2]
    -- Compare `(m + n) + 1` with `(m + 1) + n`
    have hfin : ∀ (k : Nat) (hk : k = (m + n) + 1) (c : Fin k → R.Carrier) (g : Fin k → M.Carrier),
        c ⟨0, by omega⟩ = c1 ⟨0, Nat.zero_lt_succ m⟩ →
        g ⟨0, by omega⟩ = g1 ⟨0, Nat.zero_lt_succ m⟩ →
        (∀ i : Fin (m + n), c ⟨i.val + 1, by omega⟩ = if h : i.val < m then c1 ⟨i.val + 1, by omega⟩ else c2 ⟨i.val - m, by omega⟩) →
        (∀ i : Fin (m + n), g ⟨i.val + 1, by omega⟩ = if h : i.val < m then g1 ⟨i.val + 1, by omega⟩ else g2 ⟨i.val - m, by omega⟩) →
        M.add (M.smul (c1 ⟨0, Nat.zero_lt_succ m⟩) (g1 ⟨0, Nat.zero_lt_succ m⟩))
          (finLinComb R M (m + n)
            (fun i => if h : i.val < m then c1 ⟨i.val + 1, by omega⟩ else c2 ⟨i.val - m, by omega⟩)
            (fun i => if h : i.val < m then g1 ⟨i.val + 1, by omega⟩ else g2 ⟨i.val - m, by omega⟩)) =
        finLinComb R M k c g := by
      intro k hk c g hc0 hg0 hcs hgs
      subst hk
      dsimp only [finLinComb]
      rw [hc0, hg0]
      congr 1
      congr 1
      · funext i; exact (hcs i).symm
      · funext i; exact (hgs i).symm
    apply hfin ((m + 1) + n) hsucc _ _
    · simp
    · simp
    · intro i
      by_cases hi : i.val < m
      · have h1 : i.val + 1 < m + 1 := by omega
        simp only [dif_pos h1, dif_pos hi]
      · have h1 : ¬ i.val + 1 < m + 1 := by omega
        simp only [dif_neg h1, dif_neg hi]
        congr 1; apply Fin.ext; dsimp; omega
    · intro i
      by_cases hi : i.val < m
      · have h1 : i.val + 1 < m + 1 := by omega
        simp only [dif_pos h1, dif_pos hi]
      · have h1 : ¬ i.val + 1 < m + 1 := by omega
        simp only [dif_neg h1, dif_neg hi]
        congr 1; apply Fin.ext; dsimp; omega

/-! ### Part 1a & 1b: 4-Term Exact Sequence & Finite Generation Transfer -/

private theorem cechDiff0_add {R : CommRingData} (G : TwoCoverGluing R)
    (a b : G.M0.Carrier × G.M1.Carrier) :
    cechDiff0 G (G.M0.add a.1 b.1, G.M1.add a.2 b.2) =
    G.M01.add (cechDiff0 G a) (cechDiff0 G b) := by
  dsimp only [cechDiff0]
  rw [G.rho0.map_add, G.rho1.map_add, neg_add, G.M01.add_assoc,
    ← G.M01.add_assoc (G.rho0.toFun b.1), G.M01.add_comm (G.rho0.toFun b.1),
    G.M01.add_assoc (G.M01.neg (G.rho1.toFun a.2)), ← G.M01.add_assoc]

private theorem cechDiff0_zero {R : CommRingData} (G : TwoCoverGluing R) :
    cechDiff0 G (G.M0.zero, G.M1.zero) = G.M01.zero := by
  dsimp only [cechDiff0]
  rw [modHom_zero G.rho0, modHom_zero G.rho1, neg_zero, G.M01.zero_add]

private def cechH1Proj_hom {R : CommRingData} (G : TwoCoverGluing R) : ModHom G.M01 (cechH1Mod G) where
  toFun := cechH1Proj G
  map_add _ _ := rfl
  map_smul _ _ := rfl

private theorem part1a (R : CommRingData) (G : TwoCoverGluing R) :
    (∀ x y : GlobalSections G, x.1 = y.1 → x = y) ∧
    (∀ p : G.M0.Carrier × G.M1.Carrier,
      cechDiff0 G p = G.M01.zero ↔ ∃ x : GlobalSections G, x.1 = p) ∧
    (∀ c : CechH1 G, ∃ x : G.M01.Carrier, cechH1Proj G x = c) ∧
    (∀ x : G.M01.Carrier,
      cechH1Proj G x = (cechH1Mod G).zero ↔ ∃ p : G.M0.Carrier × G.M1.Carrier, cechDiff0 G p = x) := by
  refine ⟨fun _ _ h => Subtype.ext h, ?_, ?_, ?_⟩
  · intro p
    constructor
    · intro h
      exact ⟨⟨p, eq_of_add_neg_zero G.M01 h⟩, rfl⟩
    · rintro ⟨⟨q, hq⟩, rfl⟩
      dsimp only [cechDiff0]
      rw [hq, G.M01.add_neg]
  · intro c
    exact Quot.inductionOn c fun x => ⟨x, rfl⟩
  · intro x
    constructor
    · intro hx
      let P : CechH1 G → Prop :=
        Quot.lift (fun y => ∃ p : G.M0.Carrier × G.M1.Carrier, cechDiff0 G p = y) (fun y1 y2 ⟨p, hp⟩ => propext ⟨
          fun ⟨q, hq⟩ => by
            -- `y1 - y2 = cechDiff0 p`, `cechDiff0 q = y1`, so `y2 = cechDiff0 (q - p)`
            refine ⟨(G.M0.add q.1 (G.M0.neg p.1), G.M1.add q.2 (G.M1.neg p.2)), ?_⟩
            rw [cechDiff0_add G q (G.M0.neg p.1, G.M1.neg p.2)]
            have hneg_p : cechDiff0 G (G.M0.neg p.1, G.M1.neg p.2) = G.M01.neg (cechDiff0 G p) := by
              dsimp only [cechDiff0]
              rw [modHom_neg, modHom_neg, neg_add]
            rw [hneg_p, hq, ← hp, neg_add, ← G.M01.add_assoc, G.M01.add_neg, G.M01.zero_add]
            have hnn : G.M01.neg (G.M01.neg y2) = y2 := by
              have h := G.M01.add_neg (G.M01.neg y2)
              have h2 := congrArg (fun t => G.M01.add y2 t) h
              rw [← G.M01.add_assoc, G.M01.add_neg, G.M01.zero_add, add_zero] at h2
              exact h2
            exact hnn,
          fun ⟨q, hq⟩ => by
            refine ⟨(G.M0.add p.1 q.1, G.M1.add p.2 q.2), ?_⟩
            rw [cechDiff0_add, ← hp, hq, G.M01.add_assoc, neg_add_self, add_zero]⟩)
      have h0 : P (cechH1Mod G).zero := ⟨(G.M0.zero, G.M1.zero), cechDiff0_zero G⟩
      rw [← hx] at h0
      exact h0
    · rintro ⟨p, rfl⟩
      apply Quot.sound
      refine ⟨p, ?_⟩
      rw [neg_zero, add_zero]

private theorem part1b (R : CommRingData) (G : TwoCoverGluing R) :
    (ModData.IsFG R G.M01 → ModData.IsFG R (cechH1Mod G)) ∧
    (ModData.IsFG R G.M0 → ModData.IsFG R G.M1 →
      ModData.IsFG R (cechH1Mod G) → ModData.IsFG R G.M01) := by
  constructor
  · rintro ⟨n, g, hg⟩
    refine ⟨n, fun i => cechH1Proj G (g i), fun c => ?_⟩
    obtain ⟨x, rfl⟩ := (part1a R G).2.2.1 c
    obtain ⟨coeffs, hcoeffs⟩ := hg x
    refine ⟨coeffs, ?_⟩
    rw [hcoeffs]
    exact modHom_finLinComb (cechH1Proj_hom G) n coeffs g
  · rintro ⟨n0, g0, hg0⟩ ⟨n1, g1, hg1⟩ ⟨n2, g2, hg2⟩
    -- Lift each `g2 i` to `M01`
    have hlift : ∀ i : Fin n2, ∃ y : G.M01.Carrier, cechH1Proj G y = g2 i :=
      fun i => (part1a R G).2.2.1 (g2 i)
    let g2' : Fin n2 → G.M01.Carrier := fun i => Classical.choose (hlift i)
    have hg2' : ∀ i : Fin n2, cechH1Proj G (g2' i) = g2 i := fun i => Classical.choose_spec (hlift i)
    let gens01 : Fin (n0 + n1) → G.M01.Carrier := fun i =>
      if h : i.val < n0 then G.rho0.toFun (g0 ⟨i.val, h⟩)
      else G.M01.neg (G.rho1.toFun (g1 ⟨i.val - n0, by omega⟩))
    let gens : Fin ((n0 + n1) + n2) → G.M01.Carrier := fun i =>
      if h : i.val < n0 + n1 then gens01 ⟨i.val, h⟩ else g2' ⟨i.val - (n0 + n1), by omega⟩
    refine ⟨(n0 + n1) + n2, gens, fun x => ?_⟩
    obtain ⟨c2, hc2⟩ := hg2 (cechH1Proj G x)
    let x2 := finLinComb R G.M01 n2 c2 g2'
    have hproj : cechH1Proj G (G.M01.add x (G.M01.neg x2)) = (cechH1Mod G).zero := by
      have h1 : cechH1Proj G x2 = cechH1Proj G x := by
        rw [hc2]
        have := modHom_finLinComb (cechH1Proj_hom G) n2 c2 g2'
        dsimp only [cechH1Proj_hom] at this
        rw [this]
        congr 1; funext i; exact hg2' i
      change (cechH1Mod G).add (cechH1Proj G x) ((cechH1Mod G).neg (cechH1Proj G x2)) = (cechH1Mod G).zero
      rw [h1]
      exact (cechH1Mod G).add_neg _
    obtain ⟨⟨m0, m1⟩, hm⟩ := ((part1a R G).2.2.2 _).mp hproj
    obtain ⟨c0, hc0⟩ := hg0 m0
    obtain ⟨c1, hc1⟩ := hg1 m1
    let c01 : Fin (n0 + n1) → R.Carrier := fun i =>
      if h : i.val < n0 then c0 ⟨i.val, h⟩ else c1 ⟨i.val - n0, by omega⟩
    let cAll : Fin ((n0 + n1) + n2) → R.Carrier := fun i =>
      if h : i.val < n0 + n1 then c01 ⟨i.val, h⟩ else c2 ⟨i.val - (n0 + n1), by omega⟩
    refine ⟨cAll, ?_⟩
    have hx_eq : x = G.M01.add (cechDiff0 G (m0, m1)) x2 := by
      rw [hm, G.M01.add_assoc, neg_add_self, add_zero]
    rw [hx_eq]
    have hdiff : cechDiff0 G (m0, m1) = finLinComb R G.M01 (n0 + n1) c01 gens01 := by
      dsimp only [cechDiff0]
      rw [hc0, hc1, modHom_finLinComb G.rho0, modHom_finLinComb G.rho1]
      let hneg_hom : ModHom G.M01 G.M01 := ⟨G.M01.neg, neg_add G.M01, fun r y => by
        have h0 : G.M01.smul r G.M01.zero = G.M01.zero := by
          have h1 : G.M01.add (G.M01.smul r G.M01.zero) (G.M01.smul r G.M01.zero) =
              G.M01.add (G.M01.smul r G.M01.zero) G.M01.zero := by
            rw [← G.M01.smul_add, G.M01.zero_add, add_zero]
          have h2 := congrArg (fun t => G.M01.add (G.M01.neg (G.M01.smul r G.M01.zero)) t) h1
          rw [← G.M01.add_assoc, ← G.M01.add_assoc, neg_add_self, G.M01.zero_add, G.M01.zero_add] at h2
          exact h2
        have h1 : G.M01.add (G.M01.smul r y) (G.M01.smul r (G.M01.neg y)) = G.M01.zero := by
          rw [← G.M01.smul_add, G.M01.add_neg, h0]
        have h2 := congrArg (fun t => G.M01.add (G.M01.neg (G.M01.smul r y)) t) h1
        rw [← G.M01.add_assoc, neg_add_self, G.M01.zero_add, add_zero] at h2
        exact h2.symm⟩
      have hneg_eq := modHom_finLinComb hneg_hom n1 c1 (fun i => G.rho1.toFun (g1 i))
      dsimp only [hneg_hom] at hneg_eq
      rw [hneg_eq]
      exact finLinComb_append G.M01 n0 n1 c0 c1 (fun i => G.rho0.toFun (g0 i)) (fun i => G.M01.neg (G.rho1.toFun (g1 i)))
    rw [hdiff]
    exact finLinComb_append G.M01 (n0 + n1) n2 c01 c2 gens01 g2'

/-! ### Part 2: qcqs Mayer-Vietoris Long Exact Sequence -/

private theorem part2 (R : CommRingData) (S : MayerVietorisSystem R)
    (hacyc : ∀ (q : Nat), 1 ≤ q → ∀ y : (S.cover q).Carrier, y = (S.cover q).zero) :
    (∀ z : (S.total 1).Carrier, ∃ x : (S.inter 0).Carrier, (S.delta 0).toFun x = z) ∧
    (∀ (q : Nat), 1 ≤ q →
      (∀ x1 x2 : (S.inter q).Carrier, (S.delta q).toFun x1 = (S.delta q).toFun x2 → x1 = x2) ∧
      (∀ z : (S.total (q + 1)).Carrier, ∃ x : (S.inter q).Carrier, (S.delta q).toFun x = z) ∧
      (ModData.IsFG R (S.inter q) ↔ ModData.IsFG R (S.total (q + 1)))) := by
  constructor
  · intro z
    exact (S.exact_total 0 z).mp (hacyc 1 (Nat.le_refl 1) _)
  · intro q hq
    have hinj : ∀ x1 x2 : (S.inter q).Carrier, (S.delta q).toFun x1 = (S.delta q).toFun x2 → x1 = x2 := by
      intro x1 x2 h
      apply eq_of_add_neg_zero (S.inter q)
      have h0 : (S.delta q).toFun ((S.inter q).add x1 ((S.inter q).neg x2)) = (S.total (q + 1)).zero := by
        rw [(S.delta q).map_add, modHom_neg, h, (S.total (q + 1)).add_neg]
      obtain ⟨y, hy⟩ := (S.exact_inter q _).mp h0
      rw [hacyc q hq y, modHom_zero] at hy
      exact hy.symm
    have hsurj : ∀ z : (S.total (q + 1)).Carrier, ∃ x : (S.inter q).Carrier, (S.delta q).toFun x = z :=
      fun z => (S.exact_total q z).mp (hacyc (q + 1) (by omega) _)
    refine ⟨hinj, hsurj, ?_⟩
    constructor
    · rintro ⟨n, g, hg⟩
      refine ⟨n, fun i => (S.delta q).toFun (g i), fun z => ?_⟩
      obtain ⟨x, rfl⟩ := hsurj z
      obtain ⟨c, hc⟩ := hg x
      exact ⟨c, by rw [hc, modHom_finLinComb]⟩
    · rintro ⟨n, g, hg⟩
      let g' : Fin n → (S.inter q).Carrier := fun i => Classical.choose (hsurj (g i))
      have hg' : ∀ i : Fin n, (S.delta q).toFun (g' i) = g i := fun i => Classical.choose_spec (hsurj (g i))
      refine ⟨n, g', fun x => ?_⟩
      obtain ⟨c, hc⟩ := hg ((S.delta q).toFun x)
      refine ⟨c, hinj _ _ ?_⟩
      rw [hc, modHom_finLinComb]
      congr 1; funext i; exact (hg' i).symm

/-! ### Part 3: Affine Line with Doubled Origin (`Z[t]`, `Z[t, t⁻¹]`) -/

private theorem poly1ActRaw_vanish_lt (L : List (Nat × Int)) (g : Int → Int) (m : Int)
    (hg : ∀ k : Int, k < m → g k = 0) : ∀ k : Int, k < m → poly1ActRaw L g k = 0 := by
  intro k hk
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, c⟩
    dsimp only [poly1ActRaw]
    rw [hg (k - (a : Int)) (by omega), Int.mul_zero, Int.zero_add, ih]

private theorem poly1_finLinComb_vanish_lt :
    ∀ (n : Nat) (c : Fin n → poly1Ring.Carrier) (g : Fin n → laurent1Mod.Carrier) (m : Int),
      (∀ i : Fin n, ∀ k : Int, k < m → (g i).1 k = 0) →
      ∀ k : Int, k < m → (finLinComb poly1Ring laurent1Mod n c g).1 k = 0
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, c, g, m, hg, k, hk => by
    dsimp only [finLinComb]
    have h1 : (laurent1Mod.smul (c ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩)).1 k = 0 := by
      exact Quot.inductionOn (c ⟨0, Nat.zero_lt_succ n⟩) fun L =>
        poly1ActRaw_vanish_lt L (g ⟨0, Nat.zero_lt_succ n⟩).1 m (hg ⟨0, Nat.zero_lt_succ n⟩) k hk
    have h2 := poly1_finLinComb_vanish_lt n (fun i => c i.succ) (fun i => g i.succ) m
      (fun i => hg i.succ) k hk
    change (laurent1Mod.smul (c ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩)).1 k +
      (finLinComb poly1Ring laurent1Mod n (fun i => c i.succ) (fun i => g i.succ)).1 k = 0
    rw [h1, h2]; rfl

private theorem poly1SubMod_isFG : ModData.IsFG poly1Ring poly1SubMod := by
  let one1 : poly1SubMod.Carrier := ⟨⟨fun k => if k = 0 then 1 else 0,
    ⟨1, fun k hk => by dsimp only; rw [if_neg (by omega)]⟩⟩,
    fun k hk => by dsimp only; rw [if_neg (by omega)]⟩
  refine ⟨1, fun _ => one1, fun f => ?_⟩
  rcases f.1.2 with ⟨N, hN⟩
  -- Build polynomial `p = ∑_{a < N} f(a) t^a`
  let mkList : Nat → List (Nat × Int) := Nat.rec [] (fun a acc => (a, f.1.1 (a : Int)) :: acc)
  have hact : ∀ (M : Nat) (k : Int),
      poly1ActRaw (mkList M) one1.1.1 k = if 0 ≤ k ∧ k < (M : Int) then f.1.1 k else 0 := by
    intro M
    induction M with
    | zero => intro k; dsimp [mkList, poly1ActRaw]; split <;> first | rfl | omega
    | succ M ih =>
      intro k
      dsimp only [mkList, poly1ActRaw]
      rw [ih k]
      by_cases hkM : k = (M : Int)
      · subst hkM
        have h0 : (M : Int) - (M : Int) = 0 := by omega
        have hnot : ¬ (0 ≤ (M : Int) ∧ (M : Int) < (M : Int)) := by omega
        have hpos : 0 ≤ (M : Int) ∧ (M : Int) < ((M + 1 : Nat) : Int) := by omega
        dsimp only [one1]
        rw [h0, if_pos rfl, Int.mul_one, if_neg hnot, Int.add_zero, if_pos hpos]
      · have hne0 : k - (M : Int) ≠ 0 := by omega
        dsimp only [one1]
        rw [if_neg hne0, Int.mul_zero, Int.zero_add]
        by_cases h1 : 0 ≤ k ∧ k < (M : Int)
        · have h2 : 0 ≤ k ∧ k < ((M + 1 : Nat) : Int) := by omega
          rw [if_pos h1, if_pos h2]
        · have h2 : ¬ (0 ≤ k ∧ k < ((M + 1 : Nat) : Int)) := by omega
          rw [if_neg h1, if_neg h2]
  refine ⟨fun _ => Quot.mk poly1Rel (mkList N), ?_⟩
  apply Subtype.ext; apply Subtype.ext; funext k
  dsimp only [finLinComb]
  change f.1.1 k = poly1ActRaw (mkList N) one1.1.1 k + 0
  rw [Int.add_zero, hact N k]
  by_cases hk : 0 ≤ k ∧ k < (N : Int)
  · rw [if_pos hk]
  · rw [if_neg hk]
    by_cases hneg : k < 0
    · exact f.2 k hneg
    · exact hN k (by omega)

private theorem laurent1Mod_not_isFG : ¬ ModData.IsFG poly1Ring laurent1Mod := by
  rintro ⟨n, g, hg⟩
  -- Find a uniform lower bound `m : Int` such that `(g i).1 k = 0` for all `i` and `k < m`
  have hex : ∀ (r : Nat) (gs : Fin r → laurent1Mod.Carrier),
      ∃ m : Int, ∀ (i : Fin r) (k : Int), k < m → (gs i).1 k = 0 := by
    intro r
    induction r with
    | zero => intro _; exact ⟨0, fun i => i.elim0⟩
    | succ r ih =>
      intro gs
      obtain ⟨m1, hm1⟩ := ih (fun i => gs i.succ)
      obtain ⟨N0, hN0⟩ := (gs ⟨0, Nat.zero_lt_succ r⟩).2
      refine ⟨min m1 (-(N0 : Int)), fun i k hk => ?_⟩
      cases i using Fin.cases with
      | zero => exact hN0 k (by omega)
      | succ j => exact hm1 j k (by omega)
  obtain ⟨m, hm⟩ := hex n g
  let target : laurent1Mod.Carrier := ⟨fun k => if k = m - 1 then 1 else 0,
    ⟨(m - 1).natAbs + 1, fun k hk => by dsimp only; rw [if_neg (by omega)]⟩⟩
  obtain ⟨c, hc⟩ := hg target
  have h1 := congrArg (fun f : Laurent1 => f.1 (m - 1)) hc
  have h0 := poly1_finLinComb_vanish_lt n c g m hm (m - 1) (by omega)
  dsimp only [target] at h1
  rw [if_pos rfl, h0] at h1
  omega

private theorem part3 :
    ModData.IsFG poly1Ring doubledLineGluing.M0 ∧
    ModData.IsFG poly1Ring doubledLineGluing.M1 ∧
    ¬ ModData.IsFG poly1Ring doubledLineGluing.M01 ∧
    ¬ ModData.IsFG poly1Ring (cechH1Mod doubledLineGluing) := by
  refine ⟨poly1SubMod_isFG, poly1SubMod_isFG, laurent1Mod_not_isFG, fun hfg => ?_⟩
  exact laurent1Mod_not_isFG ((part1b poly1Ring doubledLineGluing).2 poly1SubMod_isFG poly1SubMod_isFG hfg)

/-! ### Part 4: Affine Plane with Doubled Origin (`Z[x, y]`, Hartogs, `H¹(A² \ {0})`) -/

private theorem poly2ActRaw_vanish_lt (L : List (Nat × Nat × Int)) (g : Int → Int → Int) (m : Int)
    (hg : ∀ i j : Int, (i < m ∨ j < m) → g i j = 0) :
    ∀ i j : Int, (i < m ∨ j < m) → poly2ActRaw L g i j = 0 := by
  intro i j hij
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    dsimp only [poly2ActRaw]
    rw [hg (i - (a : Int)) (j - (b : Int)) (by omega), Int.mul_zero, Int.zero_add, ih]

private theorem poly2_finLinComb_vanish_lt :
    ∀ (n : Nat) (c : Fin n → poly2Ring.Carrier) (g : Fin n → laurent2Mod.Carrier) (m : Int),
      (∀ t : Fin n, ∀ i j : Int, (i < m ∨ j < m) → (g t).1 i j = 0) →
      ∀ i j : Int, (i < m ∨ j < m) → (finLinComb poly2Ring laurent2Mod n c g).1 i j = 0
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, c, g, m, hg, i, j, hij => by
    dsimp only [finLinComb]
    have h1 : (laurent2Mod.smul (c ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩)).1 i j = 0 := by
      exact Quot.inductionOn (c ⟨0, Nat.zero_lt_succ n⟩) fun L =>
        poly2ActRaw_vanish_lt L (g ⟨0, Nat.zero_lt_succ n⟩).1 m (hg ⟨0, Nat.zero_lt_succ n⟩) i j hij
    have h2 := poly2_finLinComb_vanish_lt n (fun t => c t.succ) (fun t => g t.succ) m
      (fun t => hg t.succ) i j hij
    change (laurent2Mod.smul (c ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩)).1 i j +
      (finLinComb poly2Ring laurent2Mod n (fun t => c t.succ) (fun t => g t.succ)).1 i j = 0
    rw [h1, h2]; rfl

private theorem poly2SubMod_isFG : ModData.IsFG poly2Ring poly2SubMod := by
  let one2 : poly2SubMod.Carrier := ⟨⟨fun i j => if i = 0 ∧ j = 0 then 1 else 0,
    ⟨1, fun i j hij => by dsimp only; rw [if_neg (by omega)]⟩⟩,
    fun i j hij => by dsimp only; rw [if_neg (by omega)]⟩
  refine ⟨1, fun _ => one2, fun f => ?_⟩
  rcases f.1.2 with ⟨N, hN⟩
  let mkRow : Nat → Nat → List (Nat × Nat × Int) := fun a =>
    Nat.rec [] (fun b acc => (a, b, f.1.1 (a : Int) (b : Int)) :: acc)
  let mkGrid : Nat → List (Nat × Nat × Int) :=
    Nat.rec [] (fun a acc => mkRow a N ++ acc)
  have hact_app : ∀ (U V : List (Nat × Nat × Int)) (i j : Int),
      poly2ActRaw (U ++ V) one2.1.1 i j = poly2ActRaw U one2.1.1 i j + poly2ActRaw V one2.1.1 i j := by
    intro U V i j; induction U with
    | nil => dsimp [poly2ActRaw]; omega
    | cons hd tl ih => rcases hd with ⟨a, b, c⟩; dsimp [poly2ActRaw]; rw [ih]; omega
  have hact_row : ∀ (a M : Nat) (i j : Int),
      poly2ActRaw (mkRow a M) one2.1.1 i j = if i = (a : Int) ∧ 0 ≤ j ∧ j < (M : Int) then f.1.1 i j else 0 := by
    intro a M
    induction M with
    | zero => intro i j; dsimp [mkRow, poly2ActRaw]; split <;> first | rfl | omega
    | succ M ih =>
      intro i j
      dsimp only [mkRow, poly2ActRaw]
      rw [ih i j]
      by_cases hij : i = (a : Int) ∧ j = (M : Int)
      · rcases hij with ⟨rfl, rfl⟩
        have h0 : (a : Int) - (a : Int) = 0 ∧ (M : Int) - (M : Int) = 0 := ⟨by omega, by omega⟩
        dsimp only [one2]
        rw [if_pos h0, Int.mul_one, if_neg (by omega), Int.add_zero, if_pos (by omega)]
      · have hne : ¬ (i - (a : Int) = 0 ∧ j - (M : Int) = 0) := by omega
        dsimp only [one2]
        rw [if_neg hne, Int.mul_zero, Int.zero_add]
        by_cases h1 : i = (a : Int) ∧ 0 ≤ j ∧ j < (M : Int)
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
  have hact_grid : ∀ (M : Nat) (i j : Int),
      poly2ActRaw (mkGrid M) one2.1.1 i j =
        if (0 ≤ i ∧ i < (M : Int)) ∧ (0 ≤ j ∧ j < (N : Int)) then f.1.1 i j else 0 := by
    intro M
    induction M with
    | zero => intro i j; dsimp [mkGrid, poly2ActRaw]; split <;> first | rfl | omega
    | succ M ih =>
      intro i j
      dsimp only [mkGrid]
      rw [hact_app, hact_row, ih]
      by_cases hiM : i = (M : Int)
      · subst hiM
        have hih : ¬ ((0 ≤ (M : Int) ∧ (M : Int) < (M : Int)) ∧ (0 ≤ j ∧ j < (N : Int))) := by omega
        rw [if_neg hih, Int.add_zero]
        by_cases hj : 0 ≤ j ∧ j < (N : Int)
        · rw [if_pos ⟨rfl, hj⟩, if_pos ⟨⟨by omega, by omega⟩, hj⟩]
        · rw [if_neg (fun h => hj h.2), if_neg (fun h => hj h.2)]
      · rw [if_neg (fun h => hiM h.1), Int.zero_add]
        by_cases h1 : (0 ≤ i ∧ i < (M : Int)) ∧ (0 ≤ j ∧ j < (N : Int))
        · rw [if_pos h1, if_pos ⟨⟨h1.1.1, by omega⟩, h1.2⟩]
        · rw [if_neg h1, if_neg (by omega)]
  refine ⟨fun _ => Quot.mk poly2Rel (mkGrid N), ?_⟩
  apply Subtype.ext; apply Subtype.ext; funext i j
  dsimp only [finLinComb]
  change f.1.1 i j = poly2ActRaw (mkGrid N) one2.1.1 i j + 0
  rw [Int.add_zero, hact_grid N i j]
  by_cases hij : (0 ≤ i ∧ i < (N : Int)) ∧ (0 ≤ j ∧ j < (N : Int))
  · rw [if_pos hij]
  · rw [if_neg hij]
    by_cases hneg : i < 0 ∨ j < 0
    · exact f.2 i j hneg
    · exact hN i j (by omega)

private theorem part4 :
    (∀ a b : poly2SubMod.Carrier, planeToPunctured.toFun a = planeToPunctured.toFun b → a = b) ∧
    (∀ g : (globalSectionsMod puncturedPlaneGluing).Carrier,
      ∃ a : poly2SubMod.Carrier, planeToPunctured.toFun a = g) ∧
    ModData.IsFG poly2Ring doubledPlaneGluing.M01 ∧
    ModData.IsFG poly2Ring (cechH1Mod doubledPlaneGluing) ∧
    (∀ c : (cechH1Mod doubledPlaneGluing).Carrier, c = (cechH1Mod doubledPlaneGluing).zero) ∧
    ¬ ModData.IsFG poly2Ring (cechH1Mod puncturedPlaneGluing) := by
  have hinj : ∀ a b : poly2SubMod.Carrier, planeToPunctured.toFun a = planeToPunctured.toFun b → a = b := by
    intro a b h
    exact Subtype.ext (congrArg (fun g : GlobalSections puncturedPlaneGluing => g.1.1.1) h)
  have hsurj : ∀ g : (globalSectionsMod puncturedPlaneGluing).Carrier,
      ∃ a : poly2SubMod.Carrier, planeToPunctured.toFun a = g := by
    intro ⟨⟨⟨f, hf_j⟩, ⟨g', hg'_i⟩⟩, hfg⟩
    dsimp only [puncturedPlaneGluing] at hfg
    refine ⟨⟨f, fun i j hij => ?_⟩, ?_⟩
    · rcases hij with hi | hj
      · rw [hfg]; exact hg'_i i j hi
      · exact hf_j i j hj
    · apply Subtype.ext; apply Prod.ext
      · rfl
      · exact Subtype.ext hfg
  have hM01_fg : ModData.IsFG poly2Ring doubledPlaneGluing.M01 := by
    obtain ⟨n, gs, hgs⟩ := poly2SubMod_isFG
    refine ⟨n, fun i => planeToPunctured.toFun (gs i), fun g => ?_⟩
    obtain ⟨a, rfl⟩ := hsurj g
    obtain ⟨c, hc⟩ := hgs a
    exact ⟨c, by rw [hc, modHom_finLinComb]; rfl⟩
  have hH1_zero : ∀ c : (cechH1Mod doubledPlaneGluing).Carrier, c = (cechH1Mod doubledPlaneGluing).zero := by
    intro c
    obtain ⟨g, rfl⟩ := (part1a poly2Ring doubledPlaneGluing).2.2.1 c
    apply ((part1a poly2Ring doubledPlaneGluing).2.2.2 g).mpr
    obtain ⟨a, ha⟩ := hsurj g
    refine ⟨(a, poly2SubMod.zero), ?_⟩
    dsimp only [cechDiff0, doubledPlaneGluing]
    rw [modHom_zero planeToPunctured, neg_zero, add_zero, ha]
  have hH1_fg : ModData.IsFG poly2Ring (cechH1Mod doubledPlaneGluing) :=
    ⟨0, fun i => i.elim0, fun c => ⟨fun i => i.elim0, hH1_zero c⟩⟩
  have hPunc_not_fg : ¬ ModData.IsFG poly2Ring (cechH1Mod puncturedPlaneGluing) := by
    rintro ⟨n, gs, hgs⟩
    have hlift : ∀ t : Fin n, ∃ y : laurent2Mod.Carrier, cechH1Proj puncturedPlaneGluing y = gs t :=
      fun t => (part1a poly2Ring puncturedPlaneGluing).2.2.1 (gs t)
    let gs' : Fin n → laurent2Mod.Carrier := fun t => Classical.choose (hlift t)
    have hgs' : ∀ t : Fin n, cechH1Proj puncturedPlaneGluing (gs' t) = gs t :=
      fun t => Classical.choose_spec (hlift t)
    -- Uniform lower bound `m ≤ 0` for all `gs' t`
    have hex : ∀ (r : Nat) (fs : Fin r → laurent2Mod.Carrier),
        ∃ m : Int, m ≤ 0 ∧ ∀ (t : Fin r) (i j : Int), (i < m ∨ j < m) → (fs t).1 i j = 0 := by
      intro r
      induction r with
      | zero => intro _; exact ⟨0, Int.le_refl 0, fun t => t.elim0⟩
      | succ r ih =>
        intro fs
        obtain ⟨m1, hm1_le, hm1⟩ := ih (fun t => fs t.succ)
        obtain ⟨N0, hN0⟩ := (fs ⟨0, Nat.zero_lt_succ r⟩).2
        refine ⟨min m1 (-(N0 : Int)), by omega, fun t i j hij => ?_⟩
        cases t using Fin.cases with
        | zero => exact hN0 i j (by omega)
        | succ s => exact hm1 s i j (by omega)
    obtain ⟨m, hm_le, hm⟩ := hex n gs'
    let target : laurent2Mod.Carrier := ⟨fun i j => if i = m - 1 ∧ j = m - 1 then 1 else 0,
      ⟨(m - 1).natAbs + 1, fun i j hij => by dsimp only; rw [if_neg (by omega)]⟩⟩
    obtain ⟨c, hc⟩ := hgs (cechH1Proj puncturedPlaneGluing target)
    let combo := finLinComb poly2Ring laurent2Mod n c gs'
    have hproj : cechH1Proj puncturedPlaneGluing (laurent2Mod.add target (laurent2Mod.neg combo)) =
        (cechH1Mod puncturedPlaneGluing).zero := by
      have h1 : cechH1Proj puncturedPlaneGluing combo = cechH1Proj puncturedPlaneGluing target := by
        rw [hc]
        exact (modHom_finLinComb (cechH1Proj_hom puncturedPlaneGluing) n c gs').trans
          (by congr 1; funext t; exact hgs' t)
      change (cechH1Mod puncturedPlaneGluing).add (cechH1Proj puncturedPlaneGluing target)
        ((cechH1Mod puncturedPlaneGluing).neg (cechH1Proj puncturedPlaneGluing combo)) =
        (cechH1Mod puncturedPlaneGluing).zero
      rw [h1]
      exact (cechH1Mod puncturedPlaneGluing).add_neg _
    obtain ⟨⟨u, v⟩, huv⟩ := ((part1a poly2Ring puncturedPlaneGluing).2.2.2 _).mp hproj
    have heval := congrArg (fun f : Laurent2 => f.1 (m - 1) (m - 1)) huv
    have hu0 : u.1.1 (m - 1) (m - 1) = 0 := u.2 (m - 1) (m - 1) (by omega)
    have hv0 : v.1.1 (m - 1) (m - 1) = 0 := v.2 (m - 1) (m - 1) (by omega)
    have hcombo0 : combo.1 (m - 1) (m - 1) = 0 :=
      poly2_finLinComb_vanish_lt n c gs' m hm (m - 1) (m - 1) (Or.inl (by omega))
    change u.1.1 (m - 1) (m - 1) + - v.1.1 (m - 1) (m - 1) =
      target.1 (m - 1) (m - 1) + - combo.1 (m - 1) (m - 1) at heval
    rw [hu0, hv0, hcombo0] at heval
    dsimp only [target] at heval
    rw [if_pos ⟨rfl, rfl⟩] at heval
    omega
  exact ⟨hinj, hsurj, hM01_fg, hH1_fg, hH1_zero, hPunc_not_fg⟩

end OMA_mo_410652_Proof

theorem OMA.solution : type_of% @OMA.S_mo_410652.main :=
  ⟨OMA_mo_410652_Proof.part1a,
   OMA_mo_410652_Proof.part1b,
   OMA_mo_410652_Proof.part2,
   OMA_mo_410652_Proof.part3,
   OMA_mo_410652_Proof.part4⟩
