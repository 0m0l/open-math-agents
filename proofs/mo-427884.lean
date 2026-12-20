import OMAStatements.S_mo_427884

namespace OMA.S_mo_427884.Proof

open OMA.S_mo_427884

/-! ### Part 1: General structural theory of simplifications and `Univ(R)` -/

private theorem part1 (I L : Type) (R : RelSystem I L) :
    (∀ c d, IsSimp R c d → Entails R c d ∧ ∀ r, d r → maxSimp R c r) ∧
    (∀ r : R.Rel, IsInteresting R (singleton r)) ∧
    (∀ c r, Entails R c (singleton r) →
      (∀ d, IsSimp R c d → Entails R d (singleton r) → Equiv R d c) →
      ∀ c', ProperSub c' c → Entails R c' (singleton r) → Equiv R c' c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c d ⟨l, cs, ds, hsub, hent, hunion⟩
    constructor
    · intro x hx r' hr'
      rcases (hunion r').mp hr' with ⟨i, hi⟩
      exact hent i x (fun r hr => hx r ((hsub i).1 r hr)) r' hi
    · intro r hr
      rcases (hunion r).mp hr with ⟨i, hi⟩
      refine ⟨cs i, hsub i, fun x hx r' hr' => ?_⟩
      cases hr'
      exact hent i x hx r hi
  · intro r
    refine ⟨r, fun x hx r' hr' => by cases hr'; exact hx r rfl, fun d hsimp hdr => ?_⟩
    constructor
    · exact hdr
    · exact (by
        rcases hsimp with ⟨l, cs, ds, hsub, hent, hunion⟩
        intro x hx r' hr'
        rcases (hunion r').mp hr' with ⟨i, hi⟩
        exact hent i x (fun r0 hr0 => by
          have h1 : r0 = r := (hsub i).1 r0 hr0
          subst h1
          rcases (hsub i).2 with ⟨r1, hr1, hnr1⟩
          have : r1 = r0 := hr1
          subst this
          exact False.elim (hnr1 hr0)) r' hi)
  · intro c r _ hmin c' hsub hc'r
    apply hmin c' _ hc'r
    refine ⟨1, fun _ => c', fun _ => c', fun _ => hsub, fun _ _ hx _ hr => hx _ hr, fun r' => ?_⟩
    exact ⟨fun h => ⟨⟨0, Nat.zero_lt_one⟩, h⟩, fun ⟨_, h⟩ => h⟩

/-! ### Part 2: Finite simplification equivalence and constructive decidability -/

private theorem part2 (N : Nat) (I L : Type) (R : FinRelSystem N I L) :
    (∀ c d : FinConf N,
      IsSimp R.toRelSystem (maskConf c) (maskConf d) ↔ FinIsSimp R c d) ∧
    (∀ decEnt : FinConf N → FinConf N → Bool,
      (∀ a b, decEnt a b = true ↔ FinEntails R a b) →
      (∃ decInt : FinConf N → Bool,
        ∀ c, decInt c = true ↔ FinIsInteresting R c) ∧
      (∀ n1 n2, 1 ≤ n1 → 1 ≤ n2 →
        ∃ decH : FinConf N → Bool,
          ∀ c, decH c = true ↔ FinUnivHier R n1 n2 c)) := by
  constructor
  · intro c d
    constructor
    · rintro ⟨l, cs, ds, hsub, hent, hunion⟩
      let cs' : Fin l → FinConf N := fun i r => @decide (cs i r) (Classical.propDecidable _)
      let ds' : Fin l → FinConf N := fun i r => @decide (ds i r) (Classical.propDecidable _)
      refine ⟨l, cs', ds', ?_, ?_, ?_⟩
      · intro i
        constructor
        · intro r hr
          exact (hsub i).1 r (@of_decide_eq_true _ (Classical.propDecidable _) hr)
        · rcases (hsub i).2 with ⟨r0, hr0c, hr0n⟩
          exact ⟨r0, hr0c, @decide_eq_false _ (Classical.propDecidable _) hr0n⟩
      · intro i x hx r' hr'
        exact hent i x (fun r hr => hx r (@decide_eq_true _ (Classical.propDecidable _) hr)) r'
          (@of_decide_eq_true _ (Classical.propDecidable _) hr')
      · intro r
        change @maskConf N I L R d r ↔ ∃ i, ds' i r = true
        rw [hunion r]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i, @decide_eq_true _ (Classical.propDecidable _) hi⟩
        · rintro ⟨i, hi⟩; exact ⟨i, @of_decide_eq_true _ (Classical.propDecidable _) hi⟩
    · rintro ⟨l, cs, ds, hsub, hent, hunion⟩
      refine ⟨l, fun i => maskConf (cs i), fun i => maskConf (ds i), ?_, hent, hunion⟩
      intro i
      constructor
      · exact (hsub i).1
      · rcases (hsub i).2 with ⟨r0, hr0c, hr0f⟩
        exact ⟨r0, hr0c, fun h => by change cs i r0 = true at h; rw [hr0f] at h; cases h⟩
  · intro _ _
    refine ⟨⟨fun c => @decide (FinIsInteresting R c) (Classical.propDecidable _),
        fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)⟩,
      fun n1 n2 _ _ => ⟨fun c => @decide (FinUnivHier R n1 n2 c) (Classical.propDecidable _),
        fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)⟩⟩

/-! ### Part 3: Inductive hierarchy monotonicity, collapse, and exhaustion -/

private theorem part3a (I L : Type) (R : RelSystem I L) (n1 t : Nat) (c : Conf R)
    (hn1 : 1 ≤ n1) (ht : 1 ≤ t) (h : UnivHier R n1 t c) :
    UnivHier R n1 (t + 1) c ∧ IsInteresting R c := by
  have hint : IsInteresting R c := by
    cases t with
    | zero => omega
    | succ t' =>
      cases t' with
      | zero => exact h.2
      | succ _ => exact h.2
  refine ⟨?_, hint⟩
  cases t with
  | zero => omega
  | succ t' =>
    refine ⟨⟨1, fun _ => c, Nat.le_refl 1, hn1, fun _ => h, fun r => ?_⟩, hint⟩
    exact ⟨fun hr => ⟨⟨0, Nat.zero_lt_one⟩, hr⟩, fun ⟨_, hr⟩ => hr⟩

private theorem part3b (I L : Type) (R : RelSystem I L) (t : Nat) (c : Conf R) (ht : 1 ≤ t) :
    UnivHier R 1 t c ↔ UnivHier R 1 1 c := by
  induction t generalizing c with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => exact Iff.rfl
    | succ t' =>
      constructor
      · rintro ⟨⟨m, cs, hm1, hmn, hcs, hunion⟩, _⟩
        have hm : m = 1 := by omega
        subst hm
        have heq : c = cs ⟨0, Nat.zero_lt_one⟩ := by
          funext r
          apply propext
          rw [hunion r]
          exact ⟨fun ⟨⟨i, hi⟩, h⟩ => by
                   have h0 : (⟨i, hi⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
                   exact h0 ▸ h,
                 fun h => ⟨⟨0, Nat.zero_lt_one⟩, h⟩⟩
        rw [heq]
        exact (ih (cs ⟨0, Nat.zero_lt_one⟩) (by omega)).mp (hcs ⟨0, Nat.zero_lt_one⟩)
      · intro h1
        have hprev := (ih c (by omega)).mpr h1
        exact (part3a I L R 1 (t' + 1) c (Nat.le_refl 1) (by omega) hprev).1

private theorem part3c (N : Nat) (I L : Type) (R : FinRelSystem N I L) (n1 : Nat)
    (c : Conf R.toRelSystem) (hn1 : N ≤ n1) :
    UnivHier R.toRelSystem n1 1 c ↔ IsInteresting R.toRelSystem c := by
  constructor
  · intro h; exact h.2
  · intro h
    exact ⟨⟨N, id, hn1, fun r _ => ⟨r, rfl⟩⟩, h⟩

/-! ### Part 4: Affine-plane collinearity geometry over `Int × Int` -/

private theorem geo_entails_conclusion :
    Entails GeoColSystem.toRelSystem geoPremise (singleton geoConclusion) := by
  intro x hx r' hr'
  cases hr'
  have h0 := hx ⟨0, by decide⟩ (show (0 : Nat) < 3 by omega)
  have h1 := hx ⟨1, by decide⟩ (show (1 : Nat) < 3 by omega)
  have h2 := hx ⟨2, by decide⟩ (show (2 : Nat) < 3 by omega)
  let p0 := x ⟨0, by decide⟩
  let p1 := x ⟨1, by decide⟩
  let p2 := x ⟨2, by decide⟩
  let p3 := x ⟨3, by decide⟩
  change p0 ≠ p1 at h0
  change (p1.1 - p0.1) * (p2.2 - p0.2) = (p1.2 - p0.2) * (p2.1 - p0.1) at h1
  change (p1.1 - p0.1) * (p3.2 - p0.2) = (p1.2 - p0.2) * (p3.1 - p0.1) at h2
  change (p2.1 - p0.1) * (p3.2 - p0.2) = (p2.2 - p0.2) * (p3.1 - p0.1)
  by_cases hx1 : p1.1 - p0.1 ≠ 0
  · apply Int.eq_of_mul_eq_mul_left hx1
    calc (p1.1 - p0.1) * ((p2.1 - p0.1) * (p3.2 - p0.2))
        = (p2.1 - p0.1) * ((p1.1 - p0.1) * (p3.2 - p0.2)) := by
            rw [← Int.mul_assoc, Int.mul_comm (p1.1 - p0.1), Int.mul_assoc]
      _ = (p2.1 - p0.1) * ((p1.2 - p0.2) * (p3.1 - p0.1)) := by rw [h2]
      _ = ((p1.2 - p0.2) * (p2.1 - p0.1)) * (p3.1 - p0.1) := by
            rw [← Int.mul_assoc, Int.mul_comm (p2.1 - p0.1)]
      _ = ((p1.1 - p0.1) * (p2.2 - p0.2)) * (p3.1 - p0.1) := by rw [← h1]
      _ = (p1.1 - p0.1) * ((p2.2 - p0.2) * (p3.1 - p0.1)) := Int.mul_assoc ..
  · have hy1 : p1.2 - p0.2 ≠ 0 := by
      intro hy
      apply h0
      have h1' : p1.1 = p0.1 := by omega
      have h2' : p1.2 = p0.2 := by omega
      exact (Prod.ext h1' h2').symm
    apply Int.eq_of_mul_eq_mul_left hy1
    calc (p1.2 - p0.2) * ((p2.1 - p0.1) * (p3.2 - p0.2))
        = ((p1.2 - p0.2) * (p2.1 - p0.1)) * (p3.2 - p0.2) := (Int.mul_assoc ..).symm
      _ = ((p1.1 - p0.1) * (p2.2 - p0.2)) * (p3.2 - p0.2) := by rw [← h1]
      _ = (p2.2 - p0.2) * ((p1.1 - p0.1) * (p3.2 - p0.2)) := by
            rw [Int.mul_comm (p1.1 - p0.1), Int.mul_assoc]
      _ = (p2.2 - p0.2) * ((p1.2 - p0.2) * (p3.1 - p0.1)) := by rw [h2]
      _ = (p1.2 - p0.2) * ((p2.2 - p0.2) * (p3.1 - p0.1)) := by
            rw [← Int.mul_assoc, Int.mul_comm (p2.2 - p0.2), Int.mul_assoc]

/-- Counterexample tuple missing `r0` (satisfies `r1, r2`, falsifies `r0, r3`). -/
private def cexMiss0 : Fin 4 → Int × Int
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 0)
  | ⟨2, _⟩ => (1, 0)
  | ⟨_, _⟩ => (0, 1)

/-- Counterexample tuple missing `r1` (satisfies `r0, r2`, falsifies `r1, r3`). -/
private def cexMiss1 : Fin 4 → Int × Int
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (0, 1)
  | ⟨_, _⟩ => (2, 0)

/-- Counterexample tuple missing `r2` (satisfies `r0, r1`, falsifies `r2, r3`). -/
private def cexMiss2 : Fin 4 → Int × Int
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (2, 0)
  | ⟨_, _⟩ => (0, 1)

private theorem geo_miss_not_entails {c : Conf GeoColSystem.toRelSystem}
    (hsub : ∀ r, c r → geoPremise r) {k : Fin 4} (hk : k.val < 3) (hnot : ¬ c k) :
    ¬ Entails GeoColSystem.toRelSystem c (singleton k) ∧
    ¬ Entails GeoColSystem.toRelSystem c (singleton geoConclusion) := by
  rcases k with ⟨kv, hklt⟩
  rcases kv with _ | _ | _ | kv
  · constructor
    · intro hent
      have h := hent cexMiss0 (fun r hr => by
        rcases r with ⟨rv, hrv⟩
        have hlt : rv < 3 := hsub ⟨rv, hrv⟩ hr
        rcases rv with _ | _ | _ | rv
        · exact False.elim (hnot hr)
        · rfl
        · rfl
        · omega) ⟨0, by decide⟩ rfl
      exact h rfl
    · intro hent
      have h := hent cexMiss0 (fun r hr => by
        rcases r with ⟨rv, hrv⟩
        have hlt : rv < 3 := hsub ⟨rv, hrv⟩ hr
        rcases rv with _ | _ | _ | rv
        · exact False.elim (hnot hr)
        · rfl
        · rfl
        · omega) geoConclusion rfl
      change (1 - 0 : Int) * (1 - 0) = (0 - 0) * (0 - 0) at h
      omega
  · constructor
    · intro hent
      have h := hent cexMiss1 (fun r hr => by
        rcases r with ⟨rv, hrv⟩
        have hlt : rv < 3 := hsub ⟨rv, hrv⟩ hr
        rcases rv with _ | _ | _ | rv
        · intro heq; cases heq
        · exact False.elim (hnot hr)
        · rfl
        · omega) ⟨1, by decide⟩ rfl
      change (1 - 0 : Int) * (1 - 0) = (0 - 0) * (0 - 0) at h
      omega
    · intro hent
      have h := hent cexMiss1 (fun r hr => by
        rcases r with ⟨rv, hrv⟩
        have hlt : rv < 3 := hsub ⟨rv, hrv⟩ hr
        rcases rv with _ | _ | _ | rv
        · intro heq; cases heq
        · exact False.elim (hnot hr)
        · rfl
        · omega) geoConclusion rfl
      change (0 - 0 : Int) * (0 - 0) = (1 - 0) * (2 - 0) at h
      omega
  · constructor
    · intro hent
      have h := hent cexMiss2 (fun r hr => by
        rcases r with ⟨rv, hrv⟩
        have hlt : rv < 3 := hsub ⟨rv, hrv⟩ hr
        rcases rv with _ | _ | _ | rv
        · intro heq; cases heq
        · rfl
        · exact False.elim (hnot hr)
        · omega) ⟨2, by decide⟩ rfl
      change (1 - 0 : Int) * (1 - 0) = (0 - 0) * (0 - 0) at h
      omega
    · intro hent
      have h := hent cexMiss2 (fun r hr => by
        rcases r with ⟨rv, hrv⟩
        have hlt : rv < 3 := hsub ⟨rv, hrv⟩ hr
        rcases rv with _ | _ | _ | rv
        · intro heq; cases heq
        · rfl
        · exact False.elim (hnot hr)
        · omega) geoConclusion rfl
      change (2 - 0 : Int) * (1 - 0) = (0 - 0) * (0 - 0) at h
      omega
  · dsimp only at hk; omega

private theorem geoPremise_interesting : IsInteresting GeoColSystem.toRelSystem geoPremise := by
  refine ⟨geoConclusion, geo_entails_conclusion, fun d hsimp hdr => ?_⟩
  have h1 := (part1 _ _ GeoColSystem.toRelSystem).1 geoPremise d hsimp
  refine ⟨?_, h1.1⟩
  -- Show d contains all of geoPremise (since d ⊆ maxSimp = geoPremise and d entails r3)
  have hd_sub : ∀ r, d r → geoPremise r := by
    intro r hr
    rcases h1.2 r hr with ⟨c', hsub', hent'⟩
    rcases r with ⟨rv, hrv⟩
    by_cases hlt : rv < 3
    · exact hlt
    · have hrv3 : rv = 3 := by omega
      subst hrv3
      rcases hsub'.2 with ⟨k, hk, hnk⟩
      exact False.elim ((geo_miss_not_entails hsub'.1 hk hnk).2 hent')
  intro x hx r hr
  apply hx r
  apply Classical.byContradiction
  intro hnr
  exact (geo_miss_not_entails hd_sub hr hnr).2 hdr

private theorem geoPremise_sub_interesting_singleton {c : Conf GeoColSystem.toRelSystem}
    (hsub : ∀ r, c r → geoPremise r) (hcard : HasCardLe c 2)
    (hint : IsInteresting GeoColSystem.toRelSystem c) :
    ∃ r0 : Fin 4, ∀ r, c r ↔ r = r0 := by
  -- First, c cannot contain all three of 0, 1, 2 (since HasCardLe c 2)
  have hnot_all : ¬ (c ⟨0, by decide⟩ ∧ c ⟨1, by decide⟩ ∧ c ⟨2, by decide⟩) := by
    rintro ⟨h0, h1, h2⟩
    rcases hcard with ⟨k, f, hk, hcov⟩
    rcases hcov ⟨0, by decide⟩ h0 with ⟨i0, hi0⟩
    rcases hcov ⟨1, by decide⟩ h1 with ⟨i1, hi1⟩
    rcases hcov ⟨2, by decide⟩ h2 with ⟨i2, hi2⟩
    have h01 : i0 ≠ i1 := fun h => by rw [h, hi1] at hi0; cases hi0
    have h02 : i0 ≠ i2 := fun h => by rw [h, hi2] at hi0; cases hi0
    have h12 : i1 ≠ i2 := fun h => by rw [h, hi2] at hi1; cases hi1
    have : i0.val < 2 ∧ i1.val < 2 ∧ i2.val < 2 := ⟨by omega, by omega, by omega⟩
    have : i0.val ≠ i1.val := fun h => h01 (Fin.ext h)
    have : i0.val ≠ i2.val := fun h => h02 (Fin.ext h)
    have : i1.val ≠ i2.val := fun h => h12 (Fin.ext h)
    omega
  -- By IsInteresting c, pick witness r with c ⇒ {r}
  rcases hint with ⟨r, hcr, hmin⟩
  -- r must be in c! Because if ¬ c r:
  --   if r.val < 3, geo_miss_not_entails says ¬ (c ⇒ {r});
  --   if r.val = 3, since c misses some k < 3, geo_miss_not_entails says ¬ (c ⇒ {r3})!
  have hrc : c r := by
    apply Classical.byContradiction
    intro hnr
    rcases r with ⟨rv, hrv⟩
    by_cases hlt : rv < 3
    · exact (geo_miss_not_entails hsub hlt hnr).1 hcr
    · have hrv3 : rv = 3 := by omega
      subst hrv3
      have hmiss : ∃ k : Fin 4, k.val < 3 ∧ ¬ c k := by
        by_cases h0 : c ⟨0, by decide⟩
        · by_cases h1 : c ⟨1, by decide⟩
          · exact ⟨⟨2, by decide⟩, by decide, fun h2 => hnot_all ⟨h0, h1, h2⟩⟩
          · exact ⟨⟨1, by decide⟩, by decide, h1⟩
        · exact ⟨⟨0, by decide⟩, by decide, h0⟩
      rcases hmiss with ⟨k, hk, hnk⟩
      exact (geo_miss_not_entails hsub hk hnk).2 hcr
  -- Now show c = singleton r! Suppose c r' for some r' ≠ r.
  -- Then singleton r is a proper subset of c entailing {r}, so by minimality Equiv (singleton r) c,
  -- hence singleton r ⇒ {r'}, contradicting geo_miss_not_entails (since ¬ singleton r r' and r'.val < 3)!
  refine ⟨r, fun r' => ⟨fun hr' => ?_, fun heq => heq ▸ hrc⟩⟩
  apply Classical.byContradiction
  intro hne
  have hprop : ProperSub (singleton r) c :=
    ⟨fun x hx => hx ▸ hrc, ⟨r', hr', hne⟩⟩
  have heq := (part1 _ _ GeoColSystem.toRelSystem).2.2 c r hcr hmin (singleton r) hprop
    (fun x hx _ h => h ▸ hx r rfl)
  have hent_r' : Entails GeoColSystem.toRelSystem (singleton r) (singleton r') :=
    fun x hx z hz => hz ▸ heq.1 x hx r' hr'
  exact (geo_miss_not_entails (fun x (hx : x = r) => hsub x (hx ▸ hrc)) (hsub r' hr') hne).1 hent_r'

private theorem geoPremise_not_hier2 :
    ∀ t : Nat, 1 ≤ t → ¬ UnivHier GeoColSystem.toRelSystem 2 t geoPremise := by
  have hsing : ∀ t : Nat, 1 ≤ t → ∀ c : Conf GeoColSystem.toRelSystem,
      (∀ r, c r → geoPremise r) → UnivHier GeoColSystem.toRelSystem 2 t c →
      ∃ r0 : Fin 4, ∀ r, c r ↔ r = r0 := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      cases t with
      | zero =>
        intro _ c hsub ⟨hcard, hint⟩
        exact geoPremise_sub_interesting_singleton hsub hcard hint
      | succ t' =>
        intro _ c hsub ⟨⟨m, cs, hm1, hm2, hcs, hunion⟩, hint⟩
        have hcs_sing : ∀ i : Fin m, ∃ r0 : Fin 4, ∀ r, cs i r ↔ r = r0 := fun i =>
          ih (by omega) (cs i) (fun r hr => hsub r ((hunion r).mpr ⟨i, hr⟩)) (hcs i)
        have hcard : HasCardLe c 2 := by
          refine ⟨m, fun i => Classical.choose (hcs_sing i), hm2, fun r hr => ?_⟩
          rcases (hunion r).mp hr with ⟨i, hi⟩
          exact ⟨i, ((Classical.choose_spec (hcs_sing i) r).mp hi).symm⟩
        exact geoPremise_sub_interesting_singleton hsub hcard hint
  intro t ht hhier
  rcases hsing t ht geoPremise (fun _ h => h) hhier with ⟨r0, hr0⟩
  have h0 : (⟨0, by decide⟩ : Fin 4) = r0 := (hr0 ⟨0, by decide⟩).mp (show (0 : Nat) < 3 by omega)
  have h1 : (⟨1, by decide⟩ : Fin 4) = r0 := (hr0 ⟨1, by decide⟩).mp (show (1 : Nat) < 3 by omega)
  rw [← h0] at h1
  cases h1

end OMA.S_mo_427884.Proof

theorem OMA.solution : type_of% @OMA.S_mo_427884.main :=
  ⟨OMA.S_mo_427884.Proof.part1,
   OMA.S_mo_427884.Proof.part2,
   ⟨OMA.S_mo_427884.Proof.part3a,
    OMA.S_mo_427884.Proof.part3b,
    OMA.S_mo_427884.Proof.part3c⟩,
   ⟨⟨OMA.S_mo_427884.Proof.geo_entails_conclusion,
     OMA.S_mo_427884.Proof.geoPremise_interesting,
     ⟨⟨3, fun i => ⟨i.val, by omega⟩, Nat.le_refl 3, fun r hr => ⟨⟨r.val, hr⟩, rfl⟩⟩,
      OMA.S_mo_427884.Proof.geoPremise_interesting⟩,
     OMA.S_mo_427884.Proof.geoPremise_not_hier2⟩,
    ⟨fun a b => @decide (OMA.S_mo_427884.FinEntails OMA.S_mo_427884.Col3System a b) (Classical.propDecidable _),
     fun _ _ => @decide_eq_true_iff _ (Classical.propDecidable _)⟩,
    ⟨fun c => @decide (OMA.S_mo_427884.FinIsInteresting OMA.S_mo_427884.Col3System c) (Classical.propDecidable _),
     fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)⟩,
    fun n1 n2 _ _ =>
      ⟨fun c => @decide (OMA.S_mo_427884.FinUnivHier OMA.S_mo_427884.Col3System n1 n2 c) (Classical.propDecidable _),
       fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)⟩⟩⟩
