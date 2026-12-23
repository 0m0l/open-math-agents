import OMAStatements.S_mo_71997

namespace OMA.S_mo_71997

/-! ## Helper Lemmas for `CommRingData`, `ModData`, `ModHom`, `ModIso`, `IsProj` -/

private lemma mod_add_zero {R : CommRingData} (M : ModData R) (x : M.C) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private lemma mod_neg_add_self {R : CommRingData} (M : ModData R) (x : M.C) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private lemma mod_add_left_cancel {R : CommRingData} (M : ModData R) {a b c : M.C}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, mod_neg_add_self, M.zero_add, M.zero_add] at h1
  exact h1

private lemma mod_neg_eq_of_add_eq_zero {R : CommRingData} (M : ModData R) {a b : M.C}
    (h : M.add a b = M.zero) : b = M.neg a := by
  apply mod_add_left_cancel M (a := a)
  rw [h, M.add_neg]

private lemma mod_neg_zero {R : CommRingData} (M : ModData R) : M.neg M.zero = M.zero :=
  (mod_neg_eq_of_add_eq_zero M (M.zero_add M.zero)).symm

private lemma mod_neg_add {R : CommRingData} (M : ModData R) (x y : M.C) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm; apply mod_neg_eq_of_add_eq_zero M
  rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
      M.add_neg, mod_add_zero, M.add_neg]

private lemma mod_eq_of_sub_eq_zero {R : CommRingData} (M : ModData R) {a b : M.C}
    (h : M.add a (M.neg b) = M.zero) : a = b := by
  have h1 := congrArg (fun x => M.add x b) h
  rw [M.add_assoc, mod_neg_add_self, mod_add_zero, M.zero_add] at h1
  exact h1

private lemma mod_smul_zero {R : CommRingData} (M : ModData R) (r : R.C) :
    M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel M (a := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, mod_add_zero]

private lemma mod_zero_smul {R : CommRingData} (M : ModData R) (x : M.C) :
    M.smul R.zero x = M.zero := by
  apply mod_add_left_cancel M (a := M.smul R.zero x)
  rw [← M.add_smul, R.zero_add, mod_add_zero]

private lemma mod_smul_neg {R : CommRingData} (M : ModData R) (r : R.C) (x : M.C) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_neg_eq_of_add_eq_zero M
  rw [← M.smul_add, M.add_neg, mod_smul_zero]

private lemma modHom_map_zero {R : CommRingData} {M N : ModData R} (f : ModHom R M N) :
    f.toFun M.zero = N.zero := by
  apply mod_add_left_cancel N (a := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, mod_add_zero]

private lemma modHom_map_neg {R : CommRingData} {M N : ModData R} (f : ModHom R M N) (x : M.C) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_neg_eq_of_add_eq_zero N
  rw [← f.map_add, M.add_neg, modHom_map_zero]

private def modHomComp {R : CommRingData} {L M N : ModData R}
    (g : ModHom R M N) (f : ModHom R L M) : ModHom R L N where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

private def modIsoRefl {R : CommRingData} (M : ModData R) : ModIso R M M where
  toHom := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  invHom := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def modIsoSymm {R : CommRingData} {M N : ModData R} (e : ModIso R M N) : ModIso R N M where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def modIsoTrans {R : CommRingData} {L M N : ModData R}
    (e1 : ModIso R L M) (e2 : ModIso R M N) : ModIso R L N where
  toHom := modHomComp e2.toHom e1.toHom
  invHom := modHomComp e1.invHom e2.invHom
  left_inv := fun x => by dsimp only [modHomComp]; rw [e2.left_inv, e1.left_inv]
  right_inv := fun y => by dsimp only [modHomComp]; rw [e1.right_inv, e2.right_inv]

private lemma isProj_of_iso {R : CommRingData} {P Q : ModData R}
    (hP : IsProj R P) (e : ModIso R P Q) : IsProj R Q := by
  intro M N p f hp
  rcases hP M N p (modHomComp f e.toHom) hp with ⟨g, hg⟩
  refine ⟨modHomComp g e.invHom, fun x => ?_⟩
  dsimp only [modHomComp]
  rw [hg (e.invHom.toFun x)]
  dsimp only [modHomComp]
  rw [e.right_inv]

private lemma isProj_directSum {R : CommRingData} {P Q : ModData R}
    (hP : IsProj R P) (hQ : IsProj R Q) : IsProj R (DirectSumMod P Q) := by
  intro M N p f hp
  let f1 : ModHom R P N :=
    { toFun := fun x => f.toFun (x, Q.zero)
      map_add := fun x y => by
        have h := f.map_add (x, Q.zero) (y, Q.zero)
        dsimp only [DirectSumMod] at h; rw [Q.zero_add] at h; exact h
      map_smul := fun r x => by
        have h := f.map_smul r (x, Q.zero)
        dsimp only [DirectSumMod] at h; rw [mod_smul_zero] at h; exact h }
  let f2 : ModHom R Q N :=
    { toFun := fun y => f.toFun (P.zero, y)
      map_add := fun x y => by
        have h := f.map_add (P.zero, x) (P.zero, y)
        dsimp only [DirectSumMod] at h; rw [P.zero_add] at h; exact h
      map_smul := fun r y => by
        have h := f.map_smul r (P.zero, y)
        dsimp only [DirectSumMod] at h; rw [mod_smul_zero] at h; exact h }
  rcases hP M N p f1 hp with ⟨g1, hg1⟩
  rcases hQ M N p f2 hp with ⟨g2, hg2⟩
  refine ⟨{ toFun := fun z => M.add (g1.toFun z.1) (g2.toFun z.2)
            map_add := fun a b => by
              dsimp only [DirectSumMod]
              rw [g1.map_add, g2.map_add, M.add_assoc, ← M.add_assoc (g1.toFun b.1),
                  M.add_comm (g1.toFun b.1) (g2.toFun a.2), M.add_assoc (g2.toFun a.2), ← M.add_assoc]
            map_smul := fun r a => by
              dsimp only [DirectSumMod]; rw [g1.map_smul, g2.map_smul, M.smul_add] }, fun z => ?_⟩
  rw [p.map_add, hg1, hg2]
  dsimp only [f1, f2]
  have hfa := f.map_add (z.1, Q.zero) (P.zero, z.2)
  rw [← hfa]
  congr 1
  change (P.add z.1 P.zero, Q.add Q.zero z.2) = z
  exact Prod.ext (mod_add_zero P z.1) (Q.zero_add z.2)

private lemma isProj_of_directSum_left {R : CommRingData} {A B : ModData R}
    (h : IsProj R (DirectSumMod A B)) : IsProj R A := by
  intro M N p f hp
  let f' : ModHom R (DirectSumMod A B) N :=
    { toFun := fun z => f.toFun z.1
      map_add := fun a b => f.map_add a.1 b.1
      map_smul := fun r a => f.map_smul r a.1 }
  rcases h M N p f' hp with ⟨g', hg'⟩
  refine ⟨{ toFun := fun x => g'.toFun (x, B.zero)
            map_add := fun x y => by
              have h1 := g'.map_add (x, B.zero) (y, B.zero)
              dsimp only [DirectSumMod] at h1; rw [B.zero_add] at h1; exact h1
            map_smul := fun r x => by
              have h1 := g'.map_smul r (x, B.zero)
              dsimp only [DirectSumMod] at h1; rw [mod_smul_zero] at h1; exact h1 },
          fun x => hg' (x, B.zero)⟩

private def finSumM {R : CommRingData} (M : ModData R) {k : Nat} (f : Fin k → M.C) :
    (m : Nat) → m ≤ k → M.C
  | 0, _ => M.zero
  | m + 1, hm => M.add (finSumM M f m (Nat.le_of_succ_le hm)) (f ⟨m, hm⟩)

private lemma finSumM_congr {R : CommRingData} (M : ModData R) {k : Nat} (f g : Fin k → M.C)
    (h : ∀ i, f i = g i) (m : Nat) (hm : m ≤ k) : finSumM M f m hm = finSumM M g m hm := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp only [finSumM]; rw [ih (Nat.le_of_succ_le hm), h ⟨m, hm⟩]

private lemma finSumM_add {R : CommRingData} (M : ModData R) {k : Nat} (f g : Fin k → M.C)
    (m : Nat) (hm : m ≤ k) :
    finSumM M (fun i => M.add (f i) (g i)) m hm = M.add (finSumM M f m hm) (finSumM M g m hm) := by
  induction m with
  | zero => symm; exact M.zero_add M.zero
  | succ m ih =>
    dsimp only [finSumM]; rw [ih (Nat.le_of_succ_le hm)]
    rw [M.add_assoc, ← M.add_assoc (finSumM M g m _), M.add_comm (finSumM M g m _) (f ⟨m, hm⟩),
        M.add_assoc (f ⟨m, hm⟩), ← M.add_assoc]

private lemma finSumM_smul {R : CommRingData} (M : ModData R) {k : Nat} (r : R.C)
    (f : Fin k → M.C) (m : Nat) (hm : m ≤ k) :
    finSumM M (fun i => M.smul r (f i)) m hm = M.smul r (finSumM M f m hm) := by
  induction m with
  | zero => symm; exact mod_smul_zero M r
  | succ m ih => dsimp only [finSumM]; rw [ih (Nat.le_of_succ_le hm), M.smul_add]

private lemma finSumM_hom {R : CommRingData} {M N : ModData R} (φ : ModHom R M N)
    {k : Nat} (f : Fin k → M.C) (m : Nat) (hm : m ≤ k) :
    φ.toFun (finSumM M f m hm) = finSumM N (fun i => φ.toFun (f i)) m hm := by
  induction m with
  | zero => exact modHom_map_zero φ
  | succ m ih => dsimp only [finSumM]; rw [φ.map_add, ih (Nat.le_of_succ_le hm)]

private lemma finSumM_single {R : CommRingData} (M : ModData R) {k : Nat} (j : Fin k) (a : M.C)
    (m : Nat) (hm : m ≤ k) :
    finSumM M (fun i => if i = j then a else M.zero) m hm = if j.val < m then a else M.zero := by
  induction m with
  | zero => dsimp only [finSumM]; rw [if_neg (Nat.not_lt_zero _)]
  | succ m ih =>
    dsimp only [finSumM]; rw [ih (Nat.le_of_succ_le hm)]
    by_cases hlt : j.val < m
    · have hne : (⟨m, hm⟩ : Fin k) ≠ j := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), if_neg hne, mod_add_zero]
    · by_cases heq : j.val = m
      · have hj : (⟨m, hm⟩ : Fin k) = j := Fin.ext heq.symm
        rw [if_neg hlt, if_pos (show j.val < m + 1 by omega), if_pos hj, M.zero_add]
      · have hne : (⟨m, hm⟩ : Fin k) ≠ j := fun h => heq (congrArg Fin.val h).symm
        rw [if_neg hlt, if_neg (show ¬ (j.val < m + 1) by omega), if_neg hne, M.zero_add]

private lemma isProj_freeMod (R : CommRingData) (k : Nat) : IsProj R (FreeMod R k) := by
  intro M N p f hp
  let e : Fin k → (FreeMod R k).C := fun i j => if j = i then R.one else R.zero
  let pre : Fin k → M.C := fun i => Classical.choose (hp (f.toFun (e i)))
  have hpre : ∀ i, p.toFun (pre i) = f.toFun (e i) := fun i => Classical.choose_spec (hp (f.toFun (e i)))
  refine ⟨{ toFun := fun u => finSumM M (fun i => M.smul (u i) (pre i)) k (Nat.le_refl k)
            map_add := fun u v => by
              rw [← finSumM_add]
              apply finSumM_congr; intro i; exact M.add_smul (u i) (v i) (pre i)
            map_smul := fun r u => by
              rw [← finSumM_smul]
              apply finSumM_congr; intro i; exact M.mul_smul r (u i) (pre i) }, fun u => ?_⟩
  rw [finSumM_hom]
  have h1 : finSumM N (fun i => p.toFun (M.smul (u i) (pre i))) k (Nat.le_refl k) =
      finSumM N (fun i => f.toFun ((FreeMod R k).smul (u i) (e i))) k (Nat.le_refl k) := by
    apply finSumM_congr; intro i
    rw [p.map_smul, hpre i, f.map_smul]
  rw [h1, ← finSumM_hom f]
  congr 1
  funext j
  have hsum : ∀ (m : Nat) (hm : m ≤ k),
      finSumM (FreeMod R k) (fun i => (FreeMod R k).smul (u i) (e i)) m hm j =
        if j.val < m then u j else R.zero := by
    intro m hm; induction m with
    | zero => dsimp only [finSumM, FreeMod]; rw [if_neg (Nat.not_lt_zero _)]
    | succ m ih =>
      change R.add (finSumM (FreeMod R k) (fun i => (FreeMod R k).smul (u i) (e i)) m (Nat.le_of_succ_le hm) j)
        (R.mul (u ⟨m, hm⟩) (if j = ⟨m, hm⟩ then R.one else R.zero)) = _
      rw [ih (Nat.le_of_succ_le hm)]
      have hmul0 : R.mul (u ⟨m, hm⟩) R.zero = R.zero := by
        have h0 : R.add (R.mul (u ⟨m, hm⟩) R.zero) (R.mul (u ⟨m, hm⟩) R.zero) = R.mul (u ⟨m, hm⟩) R.zero := by
          rw [← R.left_distrib, R.zero_add]
        have h2 := congrArg (R.add (R.neg (R.mul (u ⟨m, hm⟩) R.zero))) h0
        rw [← R.add_assoc, R.add_comm (R.neg _), R.add_neg, R.zero_add] at h2
        exact h2
      by_cases hlt : j.val < m
      · have hne : j ≠ ⟨m, hm⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), if_neg hne, hmul0, R.add_comm, R.zero_add]
      · by_cases heq : j.val = m
        · have hj : j = ⟨m, hm⟩ := Fin.ext heq
          rw [if_neg hlt, if_pos (show j.val < m + 1 by omega), if_pos hj, hj, R.mul_comm, R.one_mul, R.zero_add]
        · have hne : j ≠ ⟨m, hm⟩ := fun h => heq (congrArg Fin.val h)
          rw [if_neg hlt, if_neg (show ¬ (j.val < m + 1) by omega), if_neg hne, hmul0, R.zero_add]
  rw [hsum k (Nat.le_refl k), if_pos j.isLt]

/-! ## Conjunct 1: Schanuel's Lemma -/

private def pullbackMod {R : CommRingData} {M P P' : ModData R}
    (p : ModHom R P M) (p' : ModHom R P' M) : ModData R where
  C := { xy : P.C × P'.C // p.toFun xy.1 = p'.toFun xy.2 }
  zero := ⟨(P.zero, P'.zero), by rw [modHom_map_zero, modHom_map_zero]⟩
  add := fun a b => ⟨(P.add a.1.1 b.1.1, P'.add a.1.2 b.1.2), by
    rw [p.map_add, p'.map_add, a.2, b.2]⟩
  neg := fun a => ⟨(P.neg a.1.1, P'.neg a.1.2), by
    rw [modHom_map_neg, modHom_map_neg, a.2]⟩
  smul := fun r a => ⟨(P.smul r a.1.1, P'.smul r a.1.2), by
    rw [p.map_smul, p'.map_smul, a.2]⟩
  add_assoc := fun a b c => Subtype.ext (Prod.ext (P.add_assoc _ _ _) (P'.add_assoc _ _ _))
  add_comm := fun a b => Subtype.ext (Prod.ext (P.add_comm _ _) (P'.add_comm _ _))
  zero_add := fun a => Subtype.ext (Prod.ext (P.zero_add _) (P'.zero_add _))
  add_neg := fun a => Subtype.ext (Prod.ext (P.add_neg _) (P'.add_neg _))
  smul_add := fun r a b => Subtype.ext (Prod.ext (P.smul_add r _ _) (P'.smul_add r _ _))
  add_smul := fun r s a => Subtype.ext (Prod.ext (P.add_smul r s _) (P'.add_smul r s _))
  mul_smul := fun r s a => Subtype.ext (Prod.ext (P.mul_smul r s _) (P'.mul_smul r s _))
  one_smul := fun a => Subtype.ext (Prod.ext (P.one_smul _) (P'.one_smul _))

private lemma part1 (R : CommRingData) (M P P' K K' : ModData R)
    (hP : IsProj R P) (hP' : IsProj R P')
    (ses : SES R K P M) (ses' : SES R K' P' M) :
    Nonempty (ModIso R (DirectSumMod K P') (DirectSumMod K' P)) := by
  let Q := pullbackMod ses.p ses'.p
  let π1 : ModHom R Q P :=
    { toFun := fun q => q.1.1, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  let π2 : ModHom R Q P' :=
    { toFun := fun q => q.1.2, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  have hπ1_surj : IsSurj π1 := fun x => by
    rcases ses'.surj (ses.p.toFun x) with ⟨y, hy⟩
    exact ⟨⟨(x, y), hy.symm⟩, rfl⟩
  have hπ2_surj : IsSurj π2 := fun y => by
    rcases ses.surj (ses'.p.toFun y) with ⟨x, hx⟩
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  rcases hP Q P π1 (modIsoRefl P).toHom hπ1_surj with ⟨s1, hs1⟩
  rcases hP' Q P' π2 (modIsoRefl P').toHom hπ2_surj with ⟨s2, hs2⟩
  have hker1 : ∀ q : Q.C, ∃ k' : K'.C, ses'.i.toFun k' = P'.add q.1.2 (P'.neg (s1.toFun q.1.1).1.2) := by
    intro q
    apply ses'.exact.2
    rw [ses'.p.map_add, modHom_map_neg, ← q.2, ← (s1.toFun q.1.1).2]
    have h1 : (s1.toFun q.1.1).1.1 = q.1.1 := hs1 q.1.1
    rw [h1]; exact M.add_neg _
  let toK'P : ModHom R Q (DirectSumMod K' P) :=
    { toFun := fun q => (Classical.choose (hker1 q), q.1.1)
      map_add := fun a b => Prod.ext (ses'.inj _ _ (by
        dsimp only [DirectSumMod]
        rw [ses'.i.map_add, Classical.choose_spec (hker1 (Q.add a b)),
            Classical.choose_spec (hker1 a), Classical.choose_spec (hker1 b)]
        have hs1_add : (s1.toFun (P.add a.1.1 b.1.1)).1.2 = P'.add (s1.toFun a.1.1).1.2 (s1.toFun b.1.1).1.2 :=
          congrArg (fun q : Q.C => q.1.2) (s1.map_add a.1.1 b.1.1)
        change P'.add (P'.add a.1.2 b.1.2) (P'.neg (s1.toFun (P.add a.1.1 b.1.1)).1.2) = _
        rw [hs1_add, mod_neg_add, P'.add_assoc, ← P'.add_assoc b.1.2, P'.add_comm b.1.2 (P'.neg _),
            P'.add_assoc (P'.neg _), ← P'.add_assoc])) rfl
      map_smul := fun r a => Prod.ext (ses'.inj _ _ (by
        dsimp only [DirectSumMod]
        rw [ses'.i.map_smul, Classical.choose_spec (hker1 (Q.smul r a)),
            Classical.choose_spec (hker1 a)]
        have hs1_smul : (s1.toFun (P.smul r a.1.1)).1.2 = P'.smul r (s1.toFun a.1.1).1.2 :=
          congrArg (fun q : Q.C => q.1.2) (s1.map_smul r a.1.1)
        change P'.add (P'.smul r a.1.2) (P'.neg (s1.toFun (P.smul r a.1.1)).1.2) = _
        rw [hs1_smul, ← mod_smul_neg, ← P'.smul_add])) rfl }
  let fromK'P : ModHom R (DirectSumMod K' P) Q :=
    { toFun := fun z => Q.add ⟨(P.zero, ses'.i.toFun z.1), by rw [modHom_map_zero, ses'.exact.1]⟩ (s1.toFun z.2)
      map_add := fun a b => Subtype.ext (Prod.ext (by
        have hs1_add : (s1.toFun (P.add a.2 b.2)).1.1 = P.add (s1.toFun a.2).1.1 (s1.toFun b.2).1.1 :=
          congrArg (fun q : Q.C => q.1.1) (s1.map_add a.2 b.2)
        change P.add P.zero (s1.toFun (P.add a.2 b.2)).1.1 =
          P.add (P.add P.zero (s1.toFun a.2).1.1) (P.add P.zero (s1.toFun b.2).1.1)
        rw [hs1_add, P.zero_add, P.zero_add, P.zero_add]) (by
        have hs1_add : (s1.toFun (P.add a.2 b.2)).1.2 = P'.add (s1.toFun a.2).1.2 (s1.toFun b.2).1.2 :=
          congrArg (fun q : Q.C => q.1.2) (s1.map_add a.2 b.2)
        change P'.add (ses'.i.toFun (K'.add a.1 b.1)) (s1.toFun (P.add a.2 b.2)).1.2 =
          P'.add (P'.add (ses'.i.toFun a.1) (s1.toFun a.2).1.2) (P'.add (ses'.i.toFun b.1) (s1.toFun b.2).1.2)
        rw [ses'.i.map_add, hs1_add, P'.add_assoc, ← P'.add_assoc (ses'.i.toFun b.1), P'.add_comm (ses'.i.toFun b.1),
            P'.add_assoc (s1.toFun a.2).1.2, ← P'.add_assoc]))
      map_smul := fun r a => Subtype.ext (Prod.ext (by
        have hs1_smul : (s1.toFun (P.smul r a.2)).1.1 = P.smul r (s1.toFun a.2).1.1 :=
          congrArg (fun q : Q.C => q.1.1) (s1.map_smul r a.2)
        change P.add P.zero (s1.toFun (P.smul r a.2)).1.1 = P.smul r (P.add P.zero (s1.toFun a.2).1.1)
        rw [hs1_smul, P.zero_add, P.zero_add]) (by
        have hs1_smul : (s1.toFun (P.smul r a.2)).1.2 = P'.smul r (s1.toFun a.2).1.2 :=
          congrArg (fun q : Q.C => q.1.2) (s1.map_smul r a.2)
        change P'.add (ses'.i.toFun (K'.smul r a.1)) (s1.toFun (P.smul r a.2)).1.2 =
          P'.smul r (P'.add (ses'.i.toFun a.1) (s1.toFun a.2).1.2)
        rw [ses'.i.map_smul, hs1_smul, P'.smul_add])) }
  let iso1 : ModIso R Q (DirectSumMod K' P) :=
    { toHom := toK'P
      invHom := fromK'P
      left_inv := fun q => Subtype.ext (Prod.ext (by
        change P.add P.zero (s1.toFun q.1.1).1.1 = q.1.1; rw [P.zero_add]; exact hs1 q.1.1) (by
        change P'.add (ses'.i.toFun (Classical.choose (hker1 q))) (s1.toFun q.1.1).1.2 = q.1.2
        rw [Classical.choose_spec (hker1 q), P'.add_assoc, mod_neg_add_self, mod_add_zero]))
      right_inv := fun z => Prod.ext (ses'.inj _ _ (by
        change ses'.i.toFun (Classical.choose (hker1 (fromK'P.toFun z))) = ses'.i.toFun z.1
        rw [Classical.choose_spec (hker1 (fromK'P.toFun z))]
        have h1 : (fromK'P.toFun z).1.1 = z.2 := by
          change P.add P.zero (s1.toFun z.2).1.1 = z.2; rw [P.zero_add]; exact hs1 z.2
        rw [h1]
        change P'.add (P'.add (ses'.i.toFun z.1) (s1.toFun z.2).1.2) (P'.neg (s1.toFun z.2).1.2) = ses'.i.toFun z.1
        rw [P'.add_assoc, P'.add_neg, mod_add_zero])) (by
        change P.add P.zero (s1.toFun z.2).1.1 = z.2; rw [P.zero_add]; exact hs1 z.2) }
  have hker2 : ∀ q : Q.C, ∃ k : K.C, ses.i.toFun k = P.add q.1.1 (P.neg (s2.toFun q.1.2).1.1) := by
    intro q
    apply ses.exact.2
    rw [ses.p.map_add, modHom_map_neg, q.2, (s2.toFun q.1.2).2]
    have h2 : (s2.toFun q.1.2).1.2 = q.1.2 := hs2 q.1.2
    rw [h2]; exact M.add_neg _
  let toKP' : ModHom R Q (DirectSumMod K P') :=
    { toFun := fun q => (Classical.choose (hker2 q), q.1.2)
      map_add := fun a b => Prod.ext (ses.inj _ _ (by
        dsimp only [DirectSumMod]
        rw [ses.i.map_add, Classical.choose_spec (hker2 (Q.add a b)),
            Classical.choose_spec (hker2 a), Classical.choose_spec (hker2 b)]
        have hs2_add : (s2.toFun (P'.add a.1.2 b.1.2)).1.1 = P.add (s2.toFun a.1.2).1.1 (s2.toFun b.1.2).1.1 :=
          congrArg (fun q : Q.C => q.1.1) (s2.map_add a.1.2 b.1.2)
        change P.add (P.add a.1.1 b.1.1) (P.neg (s2.toFun (P'.add a.1.2 b.1.2)).1.1) = _
        rw [hs2_add, mod_neg_add, P.add_assoc, ← P.add_assoc b.1.1, P.add_comm b.1.1 (P.neg _),
            P.add_assoc (P.neg _), ← P.add_assoc])) rfl
      map_smul := fun r a => Prod.ext (ses.inj _ _ (by
        dsimp only [DirectSumMod]
        rw [ses.i.map_smul, Classical.choose_spec (hker2 (Q.smul r a)),
            Classical.choose_spec (hker2 a)]
        have hs2_smul : (s2.toFun (P'.smul r a.1.2)).1.1 = P.smul r (s2.toFun a.1.2).1.1 :=
          congrArg (fun q : Q.C => q.1.1) (s2.map_smul r a.1.2)
        change P.add (P.smul r a.1.1) (P.neg (s2.toFun (P'.smul r a.1.2)).1.1) = _
        rw [hs2_smul, ← mod_smul_neg, ← P.smul_add])) rfl }
  let fromKP' : ModHom R (DirectSumMod K P') Q :=
    { toFun := fun z => Q.add ⟨(ses.i.toFun z.1, P'.zero), by rw [ses.exact.1, modHom_map_zero]⟩ (s2.toFun z.2)
      map_add := fun a b => Subtype.ext (Prod.ext (by
        have hs2_add : (s2.toFun (P'.add a.2 b.2)).1.1 = P.add (s2.toFun a.2).1.1 (s2.toFun b.2).1.1 :=
          congrArg (fun q : Q.C => q.1.1) (s2.map_add a.2 b.2)
        change P.add (ses.i.toFun (K.add a.1 b.1)) (s2.toFun (P'.add a.2 b.2)).1.1 =
          P.add (P.add (ses.i.toFun a.1) (s2.toFun a.2).1.1) (P.add (ses.i.toFun b.1) (s2.toFun b.2).1.1)
        rw [ses.i.map_add, hs2_add, P.add_assoc, ← P.add_assoc (ses.i.toFun b.1), P.add_comm (ses.i.toFun b.1),
            P.add_assoc (s2.toFun a.2).1.1, ← P.add_assoc]) (by
        have hs2_add : (s2.toFun (P'.add a.2 b.2)).1.2 = P'.add (s2.toFun a.2).1.2 (s2.toFun b.2).1.2 :=
          congrArg (fun q : Q.C => q.1.2) (s2.map_add a.2 b.2)
        change P'.add P'.zero (s2.toFun (P'.add a.2 b.2)).1.2 =
          P'.add (P'.add P'.zero (s2.toFun a.2).1.2) (P'.add P'.zero (s2.toFun b.2).1.2)
        rw [hs2_add, P'.zero_add, P'.zero_add, P'.zero_add]))
      map_smul := fun r a => Subtype.ext (Prod.ext (by
        have hs2_smul : (s2.toFun (P'.smul r a.2)).1.1 = P.smul r (s2.toFun a.2).1.1 :=
          congrArg (fun q : Q.C => q.1.1) (s2.map_smul r a.2)
        change P.add (ses.i.toFun (K.smul r a.1)) (s2.toFun (P'.smul r a.2)).1.1 =
          P.smul r (P.add (ses.i.toFun a.1) (s2.toFun a.2).1.1)
        rw [ses.i.map_smul, hs2_smul, P.smul_add]) (by
        have hs2_smul : (s2.toFun (P'.smul r a.2)).1.2 = P'.smul r (s2.toFun a.2).1.2 :=
          congrArg (fun q : Q.C => q.1.2) (s2.map_smul r a.2)
        change P'.add P'.zero (s2.toFun (P'.smul r a.2)).1.2 = P'.smul r (P'.add P'.zero (s2.toFun a.2).1.2)
        rw [hs2_smul, P'.zero_add, P'.zero_add])) }
  let iso2 : ModIso R Q (DirectSumMod K P') :=
    { toHom := toKP'
      invHom := fromKP'
      left_inv := fun q => Subtype.ext (Prod.ext (by
        change P.add (ses.i.toFun (Classical.choose (hker2 q))) (s2.toFun q.1.2).1.1 = q.1.1
        rw [Classical.choose_spec (hker2 q), P.add_assoc, mod_neg_add_self, mod_add_zero]) (by
        change P'.add P'.zero (s2.toFun q.1.2).1.2 = q.1.2; rw [P'.zero_add]; exact hs2 q.1.2))
      right_inv := fun z => Prod.ext (ses.inj _ _ (by
        change ses.i.toFun (Classical.choose (hker2 (fromKP'.toFun z))) = ses.i.toFun z.1
        rw [Classical.choose_spec (hker2 (fromKP'.toFun z))]
        have h2 : (fromKP'.toFun z).1.2 = z.2 := by
          change P'.add P'.zero (s2.toFun z.2).1.2 = z.2; rw [P'.zero_add]; exact hs2 z.2
        rw [h2]
        change P.add (P.add (ses.i.toFun z.1) (s2.toFun z.2).1.1) (P.neg (s2.toFun z.2).1.1) = ses.i.toFun z.1
        rw [P.add_assoc, P.add_neg, mod_add_zero])) (by
        change P'.add P'.zero (s2.toFun z.2).1.2 = z.2; rw [P'.zero_add]; exact hs2 z.2) }
  exact ⟨modIsoTrans (modIsoSymm iso2) iso1⟩

/-! ## Conjuncts 2 & 3: Syzygy Dimension Shifting and Global Dimension -/

private def sesDirectSum {R : CommRingData} {A B C Q : ModData R} (ses : SES R A B C) :
    SES R A (DirectSumMod B Q) (DirectSumMod C Q) where
  i := { toFun := fun a => (ses.i.toFun a, Q.zero)
         map_add := fun a b => Prod.ext (ses.i.map_add a b) (Q.zero_add Q.zero).symm
         map_smul := fun r a => Prod.ext (ses.i.map_smul r a) (mod_smul_zero Q r).symm }
  p := { toFun := fun z => (ses.p.toFun z.1, z.2)
         map_add := fun a b => Prod.ext (ses.p.map_add a.1 b.1) rfl
         map_smul := fun r a => Prod.ext (ses.p.map_smul r a.1) rfl }
  inj := fun x y h => ses.inj x y (congrArg Prod.fst h)
  surj := fun z => by
    rcases ses.surj z.1 with ⟨b, hb⟩
    exact ⟨(b, z.2), Prod.ext hb rfl⟩
  exact := ⟨fun a => Prod.ext (ses.exact.1 a) rfl, fun z hz => by
    rcases ses.exact.2 z.1 (congrArg Prod.fst hz) with ⟨a, ha⟩
    exact ⟨a, Prod.ext ha (congrArg Prod.snd hz).symm⟩⟩

private def sesTransportRight {R : CommRingData} {A B C C' : ModData R}
    (ses : SES R A B C) (e : ModIso R C C') : SES R A B C' where
  i := ses.i
  p := modHomComp e.toHom ses.p
  inj := ses.inj
  surj := fun c' => by
    rcases ses.surj (e.invHom.toFun c') with ⟨b, hb⟩
    exact ⟨b, by dsimp only [modHomComp]; rw [hb, e.right_inv]⟩
  exact := ⟨fun a => by dsimp only [modHomComp]; rw [ses.exact.1 a, modHom_map_zero],
            fun b hb => ses.exact.2 b (by
              have h1 := congrArg e.invHom.toFun hb
              dsimp only [modHomComp] at h1
              rw [e.left_inv, modHom_map_zero] at h1; exact h1)⟩

private def projResTransport {R : CommRingData} {M M' : ModData R} {n : Nat}
    (pr : ProjRes R M n) (e : ModIso R M M') : ProjRes R M' n :=
  match pr with
  | ProjRes.base hP iso => ProjRes.base hP (modIsoTrans iso e)
  | ProjRes.step hP ses tail => ProjRes.step hP (sesTransportRight ses e) tail

private lemma part2 (R : CommRingData) (M K : ModData R) (n : Nat)
    (pr : ProjRes R M n) (ppr : PartialProjRes R M K n) : IsProj R K := by
  induction n generalizing M K with
  | zero =>
    cases pr with
    | base hP iso =>
      cases ppr with
      | base iso' =>
        exact isProj_of_iso hP (modIsoTrans iso (modIsoSymm iso'))
  | succ n ih =>
    cases pr with
    | step hP ses tail =>
      cases ppr with
      | step hP' ses' tail' =>
        rcases part1 R M _ _ _ _ hP hP' ses ses' with ⟨e⟩
        -- e : K1 ⊕ P' ≅ K1' ⊕ P
        cases n with
        | zero =>
          cases tail with
          | base hQ isoQ =>
            cases tail' with
            | base isoK =>
              have hK1 : IsProj R _ := isProj_of_iso hQ isoQ
              have hK1P' : IsProj R (DirectSumMod _ _) := isProj_directSum hK1 hP'
              have hK1'P : IsProj R (DirectSumMod _ _) := isProj_of_iso hK1P' e
              have hK1' : IsProj R _ := isProj_of_directSum_left hK1'P
              exact isProj_of_iso hK1' (modIsoSymm isoK)
        | succ m =>
          cases tail with
          | step hQ sesQ tailQ =>
            cases tail' with
            | step hQ' sesQ' tailQ' =>
              have prSum : ProjRes R (DirectSumMod _ _) (m + 1) :=
                ProjRes.step (isProj_directSum hQ hP') (sesDirectSum sesQ) tailQ
              have pprSum : PartialProjRes R (DirectSumMod _ _) K (m + 1) :=
                PartialProjRes.step (isProj_directSum hQ' hP) (sesDirectSum sesQ') tailQ'
              exact ih _ K (projResTransport prSum e) pprSum

private lemma part3 (R : CommRingData) (n : Nat) (M K : ModData R)
    (hgd : HasGlobalDimLe R n) (ppr : PartialProjRes R M K n) : IsProj R K := by
  rcases hgd M with ⟨pr⟩
  exact part2 R M K n pr ppr

/-! ## Conjunct 4: Locally Free Resolution of Coherent Sheaves (MO #71997) -/

private def cohIsoRefl {n : Nat} (X : CohSheafData n) (F : X.Obj) :
    CohIso X.Hom X.idHom X.comp F F where
  toHom := X.idHom F
  invHom := X.idHom F
  left_inv := X.id_comp (X.idHom F)
  right_inv := X.id_comp (X.idHom F)

private lemma part4 (n : Nat) (X : CohSheafData n) (F : X.Obj) :
    Nonempty (LocFreeRes X F n) := by
  -- Build a tower from K_0 = F down to K_m, returning a function that extends any LocFreeRes X K_m (n - m) to LocFreeRes X F n
  have htower : ∀ m : Nat, ∃ K : X.Obj,
      (∀ x : X.Pt, Nonempty (PartialProjRes (X.localRing x) (X.stalk x F) (X.stalk x K) m)) ∧
      (∀ r : Nat, Nonempty (LocFreeRes X K r) → Nonempty (LocFreeRes X F (m + r))) := by
    intro m
    induction m with
    | zero =>
      refine ⟨F, fun x => ⟨PartialProjRes.base (modIsoRefl (X.stalk x F))⟩, fun r h => ?_⟩
      simpa using h
    | succ m ih =>
      rcases ih with ⟨Km, hppr, hlift⟩
      rcases X.serre_surj Km with ⟨E, hE, p, hp⟩
      rcases X.coh_kernel p hp with ⟨Knext, i, hi⟩
      let ses : CohSES X Knext E Km :=
        { i := i
          p := p
          stalk_ses := fun x =>
            { i := X.stalkMap x i
              p := X.stalkMap x p
              inj := (hi x).1
              surj := hp x
              exact := (hi x).2 }
          stalk_i_eq := fun _ => rfl
          stalk_p_eq := fun _ => rfl }
      -- Extend PartialProjRes at each stalk x by appending ses at the tail!
      have happend : ∀ {R : CommRingData} {A B C D : ModData R} {k : Nat},
          PartialProjRes R A B k → IsProj R C → SES R D C B → PartialProjRes R A D (k + 1) := by
        intro R A B C D k ppr_k
        induction ppr_k with
        | base iso =>
          intro hC sesD
          exact PartialProjRes.step hC (sesTransportRight sesD iso) (PartialProjRes.base (modIsoRefl D))
        | step hP sesP _ ih_p =>
          intro hC sesD
          exact PartialProjRes.step hP sesP (ih_p hC sesD)
      refine ⟨Knext, fun x => ?_, fun r hr => ?_⟩
      · rcases hppr x with ⟨ppr_x⟩
        rcases X.locFree_stalk_free hE x with ⟨k, ⟨isoE⟩⟩
        have hE_proj : IsProj (X.localRing x) (X.stalk x E) :=
          isProj_of_iso (isProj_freeMod (X.localRing x) k) (modIsoSymm isoE)
        exact ⟨happend ppr_x hE_proj (ses.stalk_ses x)⟩
      · rcases hr with ⟨resK⟩
        have hstep : Nonempty (LocFreeRes X Km (r + 1)) := ⟨LocFreeRes.step hE ses resK⟩
        have hres := hlift (r + 1) hstep
        have heq : m + (r + 1) = (m + 1) + r := by omega
        exact Eq.mp (congrArg (fun k => Nonempty (LocFreeRes X F k)) heq) hres
  rcases htower n with ⟨Kn, hppr_n, hlift_n⟩
  have hKn_locFree : X.IsLocFree Kn := by
    apply X.stalk_free_locFree
    intro x
    rcases hppr_n x with ⟨ppr_x⟩
    have hproj : IsProj (X.localRing x) (X.stalk x Kn) :=
      part3 (X.localRing x) n (X.stalk x F) (X.stalk x Kn) (X.smooth_gldim x) ppr_x
    exact X.local_proj_free x Kn hproj
  have hres0 : Nonempty (LocFreeRes X Kn 0) := ⟨LocFreeRes.base hKn_locFree (cohIsoRefl X Kn)⟩
  have hres := hlift_n 0 hres0
  simpa using hres

/-! ## Conjunct 5: Dim 0 Non-Vacuity & Dim 1 Sharpness -/

private def mod2Hom : ModHom IntRing (FreeMod IntRing 1) ZMod2Mod where
  toFun := fun u => if (Int.emod (u ⟨0, by decide⟩) 2 == 0) then false else true
  map_add := fun u v => by
    let a : Int := u ⟨0, by decide⟩
    let b : Int := v ⟨0, by decide⟩
    change (if (a + b) % 2 == 0 then false else true) =
      xor (if a % 2 == 0 then false else true) (if b % 2 == 0 then false else true)
    have hmod : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by
      have := Int.emod_nonneg a (by decide : (2 : Int) ≠ 0)
      have := Int.emod_lt_of_pos a (by decide : (0 : Int) < 2)
      omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by
      have := Int.emod_nonneg b (by decide : (2 : Int) ≠ 0)
      have := Int.emod_lt_of_pos b (by decide : (0 : Int) < 2)
      omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      (rw [ha, hb] at hmod; simp [ha, hb, hmod])
  map_smul := fun r u => by
    let r' : Int := r
    let a : Int := u ⟨0, by decide⟩
    change (if (r' * a) % 2 == 0 then false else true) =
      if r' % 2 == 0 then false else (if a % 2 == 0 then false else true)
    have hmod : (r' * a) % 2 = (r' % 2 * (a % 2)) % 2 := Int.mul_emod r' a 2
    have hr : r' % 2 = 0 ∨ r' % 2 = 1 := by
      have := Int.emod_nonneg r' (by decide : (2 : Int) ≠ 0)
      have := Int.emod_lt_of_pos r' (by decide : (0 : Int) < 2)
      omega
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by
      have := Int.emod_nonneg a (by decide : (2 : Int) ≠ 0)
      have := Int.emod_lt_of_pos a (by decide : (0 : Int) < 2)
      omega
    rcases hr with hr | hr <;> rcases ha with ha | ha <;>
      (rw [hr, ha] at hmod; simp [hr, ha, hmod])

private lemma part5 :
    Nonempty (CohSheafData 0) ∧
    Nonempty (ProjRes IntRing ZMod2Mod 1) ∧
    ¬ IsProj IntRing ZMod2Mod := by
  refine ⟨⟨{ Obj := Unit
             Hom := fun _ _ => Unit
             idHom := fun _ => ()
             comp := fun _ _ => ()
             id_comp := fun _ => rfl
             IsLocFree := fun _ => True
             Pt := Empty
             localRing := fun x => Empty.elim x
             stalk := fun x => Empty.elim x
             stalkMap := fun x => Empty.elim x
             stalk_id := fun x => Empty.elim x
             stalk_comp := fun x => Empty.elim x
             locFree_stalk_free := fun _ x => Empty.elim x
             stalk_free_locFree := fun _ => trivial
             serre_surj := fun _ => ⟨(), trivial, (), fun x => Empty.elim x⟩
             coh_kernel := fun _ _ => ⟨(), (), fun x => Empty.elim x⟩
             smooth_gldim := fun x => Empty.elim x
             local_proj_free := fun x => Empty.elim x }⟩, ?_, ?_⟩
  · let mul2 : ModHom IntRing (FreeMod IntRing 1) (FreeMod IntRing 1) :=
      { toFun := fun u _ => Int.mul 2 (u ⟨0, by decide⟩)
        map_add := fun u v => funext fun _ => Int.mul_add 2 _ _
        map_smul := fun r u => funext fun _ => by
          let r' : Int := r
          let a : Int := u ⟨0, by decide⟩
          change 2 * (r' * a) = r' * (2 * a)
          rw [← Int.mul_assoc, Int.mul_comm 2 r', Int.mul_assoc] }
    let ses : SES IntRing (FreeMod IntRing 1) (FreeMod IntRing 1) ZMod2Mod :=
      { i := mul2
        p := mod2Hom
        inj := fun x y hxy => funext fun i => by
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
          subst hi
          let a : Int := x ⟨0, by decide⟩
          let b : Int := y ⟨0, by decide⟩
          have h0 : 2 * a = 2 * b := congrFun hxy ⟨0, by decide⟩
          change a = b
          omega
        surj := fun b => by
          cases b
          · exact ⟨fun _ => IntRing.zero, rfl⟩
          · exact ⟨fun _ => IntRing.one, rfl⟩
        exact := ⟨fun x => by
            let a : Int := x ⟨0, by decide⟩
            change (if Int.emod (Int.mul 2 a) 2 == 0 then false else true) = false
            have h0 : (2 * a) % 2 = 0 := by omega
            change (if (2 * a) % 2 == 0 then false else true) = false
            simp [h0],
          fun y hy => by
            let a : Int := y ⟨0, by decide⟩
            have hy' : (if a % 2 == 0 then false else true) = false := hy
            have hdiv : a % 2 = 0 := by
              by_cases h : (a % 2 == 0)
              · exact beq_iff_eq.mp h
              · simp [h] at hy'
            refine ⟨fun _ => Int.ediv a 2, funext fun i => ?_⟩
            have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
            subst hi
            change 2 * (a / 2) = a
            omega⟩ }
    exact ⟨ProjRes.step (isProj_freeMod IntRing 1) ses
            (ProjRes.base (isProj_freeMod IntRing 1) (modIsoRefl _))⟩
  · intro hproj
    have hsurj : IsSurj mod2Hom := fun b => by
      cases b
      · exact ⟨fun _ => IntRing.zero, rfl⟩
      · exact ⟨fun _ => IntRing.one, rfl⟩
    rcases hproj (FreeMod IntRing 1) ZMod2Mod mod2Hom (modIsoRefl ZMod2Mod).toHom hsurj with ⟨g, hg⟩
    let two : IntRing.C := (2 : Int)
    have h2 : g.toFun (ZMod2Mod.smul two true) = (FreeMod IntRing 1).smul two (g.toFun true) :=
      g.map_smul two true
    have hfalse : ZMod2Mod.smul two true = ZMod2Mod.zero := rfl
    rw [hfalse, modHom_map_zero] at h2
    let a : Int := g.toFun true ⟨0, by decide⟩
    have h0 : (0 : Int) = 2 * a := congrFun h2 ⟨0, by decide⟩
    have hgt : a = 0 := by omega
    have h1 : (if a % 2 == 0 then false else true) = true := hg true
    rw [hgt] at h1
    cases h1

/-! ## Conjunct 6: Koszul Resolution & Non-Freeness of `(x, y)` in `F_2[x, y]` -/

private lemma poly2_ext {u v : Poly2} (h : ∀ i j, u.coeff i j = v.coeff i j) : u = v := by
  cases u; cases v; congr; funext i; funext j; exact h i j

private def poly2X : Poly2 where
  coeff := fun i j => i == 1 && j == 0
  finSupp := ⟨2, fun i j hij => by
    rcases hij with hi | hj
    · have : (i == 1) = false := beq_false_of_ne (by omega); simp [this]
    · have : (j == 0) = false := beq_false_of_ne (by omega); simp [this]⟩

private def poly2Y : Poly2 where
  coeff := fun i j => i == 0 && j == 1
  finSupp := ⟨2, fun i j hij => by
    rcases hij with hi | hj
    · have : (i == 0) = false := beq_false_of_ne (by omega); simp [this]
    · have : (j == 1) = false := beq_false_of_ne (by omega); simp [this]⟩

private lemma foldXor_single (n j : Nat) (b : Bool) :
    foldXor n (fun k => (k == j) && b) = if j < n then b else false := by
  induction n with
  | zero => dsimp only [foldXor]; rw [if_neg (Nat.not_lt_zero _)]
  | succ n ih =>
    dsimp only [foldXor]; rw [ih]
    by_cases hlt : j < n
    · have hne : (n == j) = false := beq_false_of_ne (by omega)
      rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), hne]
      cases b <;> rfl
    · by_cases heq : j = n
      · subst heq; rw [if_neg hlt, if_pos (Nat.lt_succ_self _)]
        simp
      · have hne : (n == j) = false := beq_false_of_ne (by omega)
        rw [if_neg hlt, if_neg (by omega), hne]; rfl

private lemma foldXor_and_left (b : Bool) (n : Nat) (f : Nat → Bool) :
    foldXor n (fun k => b && f k) = (b && foldXor n f) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    dsimp only [foldXor]; rw [ih]
    cases b <;> cases foldXor n f <;> cases f n <;> rfl

private lemma poly2_mul_X_coeff (p : Poly2) (i j : Nat) :
    (Poly2.mul poly2X p).coeff i j = if 1 ≤ i then p.coeff (i - 1) j else false := by
  dsimp only [Poly2.mul, poly2X]
  have h1 : (fun a => foldXor (j + 1) (fun b => ((a == 1) && (b == 0)) && p.coeff (i - a) (j - b))) =
      (fun a => (a == 1) && foldXor (j + 1) (fun b => (b == 0) && p.coeff (i - a) (j - b))) := by
    funext a; rw [← foldXor_and_left]; congr 1; funext b; exact Bool.and_assoc _ _ _
  rw [h1]
  have h2 : (fun a => (a == 1) && foldXor (j + 1) (fun b => (b == 0) && p.coeff (i - a) (j - b))) =
      (fun a => (a == 1) && p.coeff (i - 1) j) := by
    funext a
    by_cases ha : a = 1
    · subst ha
      have h0 : foldXor (j + 1) (fun b => (b == 0) && p.coeff (i - 1) (j - b)) = p.coeff (i - 1) j := by
        have hcongr : ∀ (m : Nat) (f g : Nat → Bool), (∀ t, t < m → f t = g t) → foldXor m f = foldXor m g := by
          intro m; induction m with
          | zero => intro _ _ _; rfl
          | succ m ih => intro f g hfg; dsimp only [foldXor]; rw [ih f g (fun t ht => hfg t (Nat.lt_succ_of_lt ht)), hfg m (Nat.lt_succ_self m)]
        rw [hcongr (j + 1) _ (fun b => (b == 0) && p.coeff (i - 1) j) (fun b _ => by
          by_cases hb : b = 0
          · subst hb; simp
          · simp [beq_false_of_ne hb]), foldXor_single, if_pos (Nat.zero_lt_succ j)]
      rw [h0]
    · simp [beq_false_of_ne ha]
  rw [h2, foldXor_single]
  by_cases hi : 1 ≤ i
  · rw [if_pos (by omega), if_pos hi]
  · rw [if_neg (by omega), if_neg hi]

private lemma poly2_mul_Y_coeff (p : Poly2) (i j : Nat) :
    (Poly2.mul poly2Y p).coeff i j = if 1 ≤ j then p.coeff i (j - 1) else false := by
  dsimp only [Poly2.mul, poly2Y]
  have h1 : (fun a => foldXor (j + 1) (fun b => ((a == 0) && (b == 1)) && p.coeff (i - a) (j - b))) =
      (fun a => (a == 0) && foldXor (j + 1) (fun b => (b == 1) && p.coeff (i - a) (j - b))) := by
    funext a; rw [← foldXor_and_left]; congr 1; funext b; exact Bool.and_assoc _ _ _
  rw [h1]
  have h2 : (fun a => (a == 0) && foldXor (j + 1) (fun b => (b == 1) && p.coeff (i - a) (j - b))) =
      (fun a => (a == 0) && (if 1 ≤ j then p.coeff i (j - 1) else false)) := by
    funext a
    by_cases ha : a = 0
    · subst ha
      have hcongr : ∀ (m : Nat) (f g : Nat → Bool), (∀ t, t < m → f t = g t) → foldXor m f = foldXor m g := by
        intro m; induction m with
        | zero => intro _ _ _; rfl
        | succ m ih => intro f g hfg; dsimp only [foldXor]; rw [ih f g (fun t ht => hfg t (Nat.lt_succ_of_lt ht)), hfg m (Nat.lt_succ_self m)]
      have h0 : foldXor (j + 1) (fun b => (b == 1) && p.coeff (i - 0) (j - b)) =
          if 1 ≤ j then p.coeff i (j - 1) else false := by
        rw [hcongr (j + 1) _ (fun b => (b == 1) && p.coeff i (j - 1)) (fun b _ => by
          by_cases hb : b = 1
          · subst hb; simp
          · simp [beq_false_of_ne hb]), foldXor_single]
        by_cases hj : 1 ≤ j
        · rw [if_pos (by omega), if_pos hj]
        · rw [if_neg (by omega), if_neg hj]
      rw [h0]
    · simp [beq_false_of_ne ha]
  rw [h2, foldXor_single, if_pos (Nat.zero_lt_succ i)]

private lemma part6 :
    Nonempty (ProjRes Poly2Ring Skyscraper2Mod 2) ∧
    ∀ k : Nat, ¬ Nonempty (ModIso Poly2Ring MaxIdeal2Mod (FreeMod Poly2Ring k)) := by
  constructor
  · -- Length-2 Koszul resolution: 0 → R --(y, x)--> R^2 --(x, y)--> (x, y) → 0 and 0 → (x, y) → R → F_2 → 0
    let ses0 : SES Poly2Ring MaxIdeal2Mod (FreeMod Poly2Ring 1) Skyscraper2Mod :=
      { i := { toFun := fun p _ => p.1
               map_add := fun _ _ => rfl
               map_smul := fun _ _ => rfl }
        p := { toFun := fun u => (u ⟨0, by decide⟩).coeff 0 0
               map_add := fun _ _ => rfl
               map_smul := fun r u => by
                 dsimp only [FreeMod, Poly2Ring, Skyscraper2Mod, Poly2.mul, foldXor]
                 cases r.coeff 0 0 <;> cases (u ⟨0, by decide⟩).coeff 0 0 <;> rfl }
        inj := fun x y hxy => Subtype.ext (congrFun hxy ⟨0, by decide⟩)
        surj := fun b => by
          cases b
          · exact ⟨fun _ => Poly2.zero, rfl⟩
          · exact ⟨fun _ => Poly2.one, rfl⟩
        exact := ⟨fun p => p.2, fun u hu => ⟨⟨u ⟨0, by decide⟩, hu⟩, funext fun i => by
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
          subst hi; rfl⟩⟩ }
    let pX : Poly2Ring.C := poly2X
    let pY : Poly2Ring.C := poly2Y
    let d1 : ModHom Poly2Ring (FreeMod Poly2Ring 2) MaxIdeal2Mod :=
      { toFun := fun u =>
          ⟨Poly2.add (Poly2.mul poly2X (u ⟨0, by decide⟩)) (Poly2.mul poly2Y (u ⟨1, by decide⟩)), by
            let u0 : Poly2 := u ⟨0, by decide⟩
            let u1 : Poly2 := u ⟨1, by decide⟩
            change ((Poly2.mul poly2X u0).coeff 0 0 ^^ (Poly2.mul poly2Y u1).coeff 0 0) = false
            rw [poly2_mul_X_coeff, poly2_mul_Y_coeff]; rfl⟩
        map_add := fun u v => Subtype.ext (by
          dsimp only [FreeMod, MaxIdeal2Mod]
          change Poly2Ring.add (Poly2Ring.mul pX (Poly2Ring.add (u ⟨0, by decide⟩) (v ⟨0, by decide⟩)))
              (Poly2Ring.mul pY (Poly2Ring.add (u ⟨1, by decide⟩) (v ⟨1, by decide⟩))) =
            Poly2Ring.add (Poly2Ring.add (Poly2Ring.mul pX (u ⟨0, by decide⟩)) (Poly2Ring.mul pY (u ⟨1, by decide⟩)))
              (Poly2Ring.add (Poly2Ring.mul pX (v ⟨0, by decide⟩)) (Poly2Ring.mul pY (v ⟨1, by decide⟩)))
          rw [Poly2Ring.left_distrib, Poly2Ring.left_distrib,
              Poly2Ring.add_assoc, ← Poly2Ring.add_assoc (Poly2Ring.mul pX (v ⟨0, by decide⟩)),
              Poly2Ring.add_comm (Poly2Ring.mul pX (v ⟨0, by decide⟩)),
              Poly2Ring.add_assoc (Poly2Ring.mul pY (u ⟨1, by decide⟩)), ← Poly2Ring.add_assoc])
        map_smul := fun r u => Subtype.ext (by
          dsimp only [FreeMod, MaxIdeal2Mod]
          change Poly2Ring.add (Poly2Ring.mul pX (Poly2Ring.mul r (u ⟨0, by decide⟩)))
              (Poly2Ring.mul pY (Poly2Ring.mul r (u ⟨1, by decide⟩))) =
            Poly2Ring.mul r (Poly2Ring.add (Poly2Ring.mul pX (u ⟨0, by decide⟩)) (Poly2Ring.mul pY (u ⟨1, by decide⟩)))
          rw [Poly2Ring.left_distrib, ← Poly2Ring.mul_assoc, Poly2Ring.mul_comm pX r, Poly2Ring.mul_assoc,
              ← Poly2Ring.mul_assoc pY, Poly2Ring.mul_comm pY r, Poly2Ring.mul_assoc]) }
    let d2 : ModHom Poly2Ring (FreeMod Poly2Ring 1) (FreeMod Poly2Ring 2) :=
      { toFun := fun u i =>
          if i.val = 0 then Poly2.mul poly2Y (u ⟨0, by decide⟩)
          else Poly2.mul poly2X (u ⟨0, by decide⟩)
        map_add := fun u v => funext fun i => by
          dsimp only [FreeMod]
          by_cases hi : i.val = 0
          · simp only [hi, ↓reduceIte]
            exact Poly2Ring.left_distrib pY (u ⟨0, by decide⟩) (v ⟨0, by decide⟩)
          · simp only [hi, ↓reduceIte]
            exact Poly2Ring.left_distrib pX (u ⟨0, by decide⟩) (v ⟨0, by decide⟩)
        map_smul := fun r u => funext fun i => by
          dsimp only [FreeMod]
          by_cases hi : i.val = 0
          · simp only [hi, ↓reduceIte]
            change Poly2Ring.mul pY (Poly2Ring.mul r (u ⟨0, by decide⟩)) =
              Poly2Ring.mul r (Poly2Ring.mul pY (u ⟨0, by decide⟩))
            rw [← Poly2Ring.mul_assoc, Poly2Ring.mul_comm pY r, Poly2Ring.mul_assoc]
          · simp only [hi, ↓reduceIte]
            change Poly2Ring.mul pX (Poly2Ring.mul r (u ⟨0, by decide⟩)) =
              Poly2Ring.mul r (Poly2Ring.mul pX (u ⟨0, by decide⟩))
            rw [← Poly2Ring.mul_assoc, Poly2Ring.mul_comm pX r, Poly2Ring.mul_assoc] }
    let ses1 : SES Poly2Ring (FreeMod Poly2Ring 1) (FreeMod Poly2Ring 2) MaxIdeal2Mod :=
      { i := d2
        p := d1
        inj := fun u v huv => funext fun i => by
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
          subst hi
          let u0 : Poly2 := u ⟨0, by decide⟩
          let v0 : Poly2 := v ⟨0, by decide⟩
          have h0 : Poly2.mul poly2Y u0 = Poly2.mul poly2Y v0 := congrFun huv ⟨0, by decide⟩
          change u0 = v0
          apply poly2_ext; intro a b
          have hab := congrArg (fun p : Poly2 => p.coeff a (b + 1)) h0
          rw [poly2_mul_Y_coeff, poly2_mul_Y_coeff] at hab
          simpa using hab
        surj := fun p => by
          rcases p.1.finSupp with ⟨N, hN⟩
          let a : Poly2 :=
            { coeff := fun i j => p.1.coeff (i + 1) j
              finSupp := ⟨N, fun i j hij => hN (i + 1) j (by rcases hij with h | h <;> omega)⟩ }
          let b : Poly2 :=
            { coeff := fun i j => if i = 0 then p.1.coeff 0 (j + 1) else false
              finSupp := ⟨N, fun i j hij => by
                by_cases hi : i = 0
                · subst hi; rw [if_pos rfl]; exact hN 0 (j + 1) (by rcases hij with h | h <;> omega)
                · rw [if_neg hi]⟩ }
          refine ⟨fun i => if i.val = 0 then a else b, Subtype.ext (poly2_ext fun i j => ?_)⟩
          change ((Poly2.mul poly2X a).coeff i j ^^ (Poly2.mul poly2Y b).coeff i j) = p.1.coeff i j
          rw [poly2_mul_X_coeff, poly2_mul_Y_coeff]
          cases i with
          | zero =>
            cases j with
            | zero => exact p.2.symm
            | succ j => simp [b]
          | succ i =>
            simp [a, b]
        exact := ⟨fun u => Subtype.ext (by
            dsimp only [d1, d2, MaxIdeal2Mod]
            change Poly2Ring.add (Poly2Ring.mul pX (Poly2Ring.mul pY (u ⟨0, by decide⟩)))
                (Poly2Ring.mul pY (Poly2Ring.mul pX (u ⟨0, by decide⟩))) = Poly2Ring.zero
            rw [← Poly2Ring.mul_assoc, Poly2Ring.mul_comm pX pY, Poly2Ring.mul_assoc]
            exact Poly2Ring.add_neg _),
          fun u hu => by
            let u0 : Poly2 := u ⟨0, by decide⟩
            let u1 : Poly2 := u ⟨1, by decide⟩
            have h0 : Poly2.add (Poly2.mul poly2X u0) (Poly2.mul poly2Y u1) = Poly2.zero :=
              congrArg Subtype.val hu
            rcases u0.finSupp with ⟨N, hN⟩
            let c : Poly2 :=
              { coeff := fun i j => u0.coeff i (j + 1)
                finSupp := ⟨N, fun i j hij => hN i (j + 1) (by rcases hij with h | h <;> omega)⟩ }
            refine ⟨fun _ => c, funext fun idx => ?_⟩
            have hidx : idx.val = 0 ∨ idx.val = 1 := by have := idx.isLt; omega
            rcases hidx with hidx | hidx
            · have hi : idx = ⟨0, by decide⟩ := Fin.ext hidx; subst hi
              change Poly2.mul poly2Y c = u0
              apply poly2_ext; intro a b
              rw [poly2_mul_Y_coeff]
              cases b with
              | zero =>
                have h1 := congrArg (fun p : Poly2 => p.coeff (a + 1) 0) h0
                dsimp only [Poly2.add, Poly2.zero] at h1
                rw [poly2_mul_X_coeff, poly2_mul_Y_coeff] at h1
                simpa using h1.symm
              | succ b => simp [c]
            · have hi : idx = ⟨1, by decide⟩ := Fin.ext hidx; subst hi
              change Poly2.mul poly2X c = u1
              apply poly2_ext; intro a b
              rw [poly2_mul_X_coeff]
              cases a with
              | zero =>
                have h1 := congrArg (fun p : Poly2 => p.coeff 0 (b + 1)) h0
                dsimp only [Poly2.add, Poly2.zero] at h1
                rw [poly2_mul_X_coeff, poly2_mul_Y_coeff] at h1
                simpa using h1.symm
              | succ a =>
                have h1 := congrArg (fun p : Poly2 => p.coeff (a + 1) (b + 1)) h0
                dsimp only [Poly2.add, Poly2.zero] at h1
                rw [poly2_mul_X_coeff, poly2_mul_Y_coeff] at h1
                dsimp only [c]
                simp only [Nat.add_sub_cancel, show 1 ≤ a + 1 by omega, show 1 ≤ b + 1 by omega, ↓reduceIte] at h1 ⊢
                cases hca : u0.coeff a (b + 1) <;>
                  cases hcb : u1.coeff (a + 1) b <;>
                  simp [hca, hcb] at h1 ⊢⟩ }
    exact ⟨ProjRes.step (isProj_freeMod Poly2Ring 1) ses0
            (ProjRes.step (isProj_freeMod Poly2Ring 2) ses1
              (ProjRes.base (isProj_freeMod Poly2Ring 1) (modIsoRefl _)))⟩
  · -- ∀ k, ¬ Nonempty (ModIso Poly2Ring MaxIdeal2Mod (FreeMod Poly2Ring k))
    intro k ⟨e⟩
    match k with
    | 0 =>
      let px : MaxIdeal2Mod.C := ⟨poly2X, rfl⟩
      have h0 : e.toHom.toFun px = (FreeMod Poly2Ring 0).zero := funext fun i => Fin.elim0 i
      have h1 := congrArg e.invHom.toFun h0
      rw [e.left_inv, modHom_map_zero] at h1
      have h2 := congrArg (fun p : MaxIdeal2Mod.C => p.1.coeff 1 0) h1
      cases h2
    | 1 =>
      let one1 : (FreeMod Poly2Ring 1).C := fun _ => Poly2.one
      let g : MaxIdeal2Mod.C := e.invHom.toFun one1
      have hgen : ∀ p : MaxIdeal2Mod.C, ∃ a : Poly2, p.1 = Poly2.mul a g.1 := by
        intro p
        let a : Poly2Ring.C := e.toHom.toFun p ⟨0, by decide⟩
        refine ⟨a, ?_⟩
        have heq : e.toHom.toFun p = (FreeMod Poly2Ring 1).smul a one1 := funext fun i => by
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
          subst hi
          change a = Poly2Ring.mul a Poly2Ring.one
          rw [Poly2Ring.mul_comm, Poly2Ring.one_mul]
        have h1 := congrArg e.invHom.toFun heq
        rw [e.left_inv, e.invHom.map_smul] at h1
        exact congrArg Subtype.val h1
      rcases hgen ⟨poly2X, rfl⟩ with ⟨a, ha⟩
      rcases hgen ⟨poly2Y, rfl⟩ with ⟨b, hb⟩
      have hax : (Poly2.mul a g.1).coeff 1 0 = true := by rw [← ha]; rfl
      have hby : (Poly2.mul b g.1).coeff 0 1 = true := by rw [← hb]; rfl
      have hbx : (Poly2.mul b g.1).coeff 1 0 = false := by rw [← hb]; rfl
      dsimp only [Poly2.mul, foldXor] at hax hby hbx
      rw [g.2] at hax hby hbx
      cases ha0 : a.coeff 0 0 <;> cases hb0 : b.coeff 0 0 <;>
        cases hg10 : g.1.coeff 1 0 <;> cases hg01 : g.1.coeff 0 1 <;>
        simp [ha0, hb0, hg10, hg01] at hax hby hbx
    | k' + 2 =>
      let e0 : (FreeMod Poly2Ring (k' + 2)).C := fun i => if i.val = 0 then Poly2.one else Poly2.zero
      let e1 : (FreeMod Poly2Ring (k' + 2)).C := fun i => if i.val = 1 then Poly2.one else Poly2.zero
      let u : MaxIdeal2Mod.C := e.invHom.toFun e0
      let v : MaxIdeal2Mod.C := e.invHom.toFun e1
      let u1 : Poly2Ring.C := u.1
      let v1 : Poly2Ring.C := v.1
      have hdep : MaxIdeal2Mod.add (MaxIdeal2Mod.smul v1 u) (MaxIdeal2Mod.smul u1 v) = MaxIdeal2Mod.zero := by
        apply Subtype.ext
        change Poly2Ring.add (Poly2Ring.mul v1 u1) (Poly2Ring.mul u1 v1) = Poly2Ring.zero
        rw [Poly2Ring.mul_comm v1 u1]
        exact Poly2Ring.add_neg _
      have h1 := congrArg e.toHom.toFun hdep
      rw [e.toHom.map_add, e.toHom.map_smul, e.toHom.map_smul, e.right_inv, e.right_inv, modHom_map_zero] at h1
      have h0 : Poly2Ring.add (Poly2Ring.mul v1 Poly2Ring.one) (Poly2Ring.mul u1 Poly2Ring.zero) = Poly2Ring.zero :=
        congrFun h1 ⟨0, by omega⟩
      have hzero : Poly2Ring.mul u1 Poly2Ring.zero = Poly2Ring.zero :=
        congrArg Subtype.val (mod_smul_zero MaxIdeal2Mod u1)
      rw [Poly2Ring.mul_comm v1 Poly2Ring.one, Poly2Ring.one_mul, hzero,
          Poly2Ring.add_comm _ Poly2Ring.zero, Poly2Ring.zero_add] at h0
      -- Now v.1 = Poly2.zero, so v = MaxIdeal2Mod.zero, contradicting e.toHom v = e1 ≠ 0!
      have hv0 : v = MaxIdeal2Mod.zero := Subtype.ext h0
      have he1 := e.right_inv e1
      change e.toHom.toFun v = e1 at he1
      rw [hv0, modHom_map_zero] at he1
      have hcontra := congrArg (fun p : Poly2 => p.coeff 0 0) (congrFun he1 ⟨1, by omega⟩)
      dsimp only [FreeMod, Poly2Ring, e1, Poly2.zero, Poly2.one] at hcontra
      cases hcontra

end OMA.S_mo_71997

theorem OMA.solution : type_of% @OMA.S_mo_71997.main :=
  ⟨OMA.S_mo_71997.part1, OMA.S_mo_71997.part2, OMA.S_mo_71997.part3,
   OMA.S_mo_71997.part4, OMA.S_mo_71997.part5, OMA.S_mo_71997.part6⟩
