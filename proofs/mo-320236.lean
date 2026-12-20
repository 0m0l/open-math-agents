import OMAStatements.S_mo_320236

open OMA.S_mo_320236

/-!
# Proof for `mo-320236` (Proper Classes in Bounded Zermelo Set Theory)

Complete first-principles proof of `OMA.S_mo_320236.main`:
1. General separation and replacement laws across ZFC, Z, and BZ.
2. Concrete Zermelo model `ZModel` (`V_{ω+ω}`) with definable countable proper
   class `IterPowOmega` and failure of Replacement.
3. Concrete Bounded Zermelo model `BZModel ⊆ ZModel` satisfying `Δ₀`-Separation
   (proved via bounded Ehrenfeucht–Fraïssé games), with `Σ₁`-definable bounded
   proper class `evenClass ⊆ ω` and failure of Full Separation.
-/

/-! ## Section 1: General Separation and Replacement Laws -/

private lemma fullSep_laws (M : SetModel) (hSep : SatisfiesFullSep M) :
    (∀ C : M.Dom → Prop, IsDefinableClass M C → IsBoundedClass M C → IsSet M C) ∧
    (∀ C : M.Dom → Prop, IsProperClass M C ↔ IsDefinableClass M C ∧ ¬ IsBoundedClass M C) := by
  have h1 : ∀ C : M.Dom → Prop, IsDefinableClass M C → IsBoundedClass M C → IsSet M C := by
    rintro C ⟨φ, ρ, hφ⟩ ⟨b, hb⟩
    rcases hSep φ ρ b with ⟨s, hs⟩
    refine ⟨s, fun x => ?_⟩
    rw [hs x, ← hφ x]
    exact ⟨fun h => h.2, fun h => ⟨hb x h, h⟩⟩
  refine ⟨h1, fun C => ⟨?_, ?_⟩⟩
  · rintro ⟨hdef, hnotset⟩
    exact ⟨hdef, fun hbdd => hnotset (h1 C hdef hbdd)⟩
  · rintro ⟨hdef, hnotbdd⟩
    refine ⟨hdef, fun ⟨s, hs⟩ => hnotbdd ⟨s, fun x hx => (hs x).mpr hx⟩⟩

private lemma delta0Sep_law (M : SetModel) (hSep : SatisfiesDelta0Sep M)
    (C : M.Dom → Prop) (hD0 : IsDelta0Class M C) (hBdd : IsBoundedClass M C) :
    IsSet M C := by
  rcases hD0 with ⟨φ, ρ, hφ0, hφ⟩
  rcases hBdd with ⟨b, hb⟩
  rcases hSep φ ρ b hφ0 with ⟨s, hs⟩
  refine ⟨s, fun x => ?_⟩
  rw [hs x, ← hφ x]
  exact ⟨fun h => h.2, fun h => ⟨hb x h, h⟩⟩

private lemma replacement_law (M : SetModel) (hRep : SatisfiesReplacement M)
    (φ : SetForm) (ρ : Nat → M.Dom) (a : M.Dom)
    (hfun : ∀ x : M.Dom, M.mem x a → ∃ y : M.Dom, Sat M (extendEnv (extendEnv ρ x) y) φ ∧
      ∀ y' : M.Dom, Sat M (extendEnv (extendEnv ρ x) y') φ → y' = y) :
    IsSet M (fun y => ∃ x : M.Dom, M.mem x a ∧ Sat M (extendEnv (extendEnv ρ x) y) φ) :=
  hRep φ ρ a hfun

/-! ## Section 2: Cumulative Hierarchy `VObj` and Zermelo Model `ZModel` -/

private lemma embStage_injective : ∀ (n : Nat) (x y : Stage n), embStage n x = embStage n y → x = y
  | 0, x, y, h => by
      have hiff : ∀ m : Nat, m + 1 = x ↔ m + 1 = y := fun m => iff_of_eq (congrFun h m)
      cases x with
      | zero =>
        cases y with
        | zero => rfl
        | succ k => exact absurd ((hiff k).mpr rfl) (Nat.succ_ne_zero k)
      | succ k =>
        exact (hiff k).mp rfl
  | n + 1, s₁, s₂, h => by
      funext u
      have hu := congrFun h (embStage n u)
      have h1 : (∃ x : Stage n, embStage n x = embStage n u ∧ s₁ x) ↔ s₁ u :=
        ⟨fun ⟨x, hx, hs⟩ => (embStage_injective n x u hx) ▸ hs, fun hs => ⟨u, rfl, hs⟩⟩
      have h2 : (∃ x : Stage n, embStage n x = embStage n u ∧ s₂ x) ↔ s₂ u :=
        ⟨fun ⟨x, hx, hs⟩ => (embStage_injective n x u hx) ▸ hs, fun hs => ⟨u, rfl, hs⟩⟩
      exact propext (h1.symm.trans ((iff_of_eq hu).trans h2))

private def embIter (n : Nat) : (k : Nat) → Stage n → Stage (n + k)
  | 0, x => x
  | k + 1, x => embStage (n + k) (embIter n k x)

private lemma embIter_injective (n : Nat) :
    ∀ (k : Nat) (x y : Stage n), embIter n k x = embIter n k y → x = y
  | 0, _, _, h => h
  | k + 1, x, y, h => embIter_injective n k x y (embStage_injective (n + k) _ _ h)

private lemma mkV_embStage (n : Nat) (x : Stage n) : mkV (n + 1) (embStage n x) = mkV n x :=
  (Quot.sound (VStep.step n x)).symm

private def castStage {n m : Nat} (h : n = m) (x : Stage n) : Stage m :=
  h ▸ x

private lemma castStage_injective {n m : Nat} (h : n = m) {x y : Stage n}
    (heq : castStage h x = castStage h y) : x = y := by
  subst h; exact heq

private lemma embStage_cast {n m : Nat} (h : n = m) (x : Stage n) :
    embStage m (castStage h x) = castStage (congrArg Nat.succ h) (embStage n x) := by
  subst h; rfl

private def liftTo (n m : Nat) (h : n ≤ m) (x : Stage n) : Stage m :=
  castStage (Nat.add_sub_cancel' h) (embIter n (m - n) x)

private lemma liftTo_self (n : Nat) (x : Stage n) : liftTo n n (Nat.le_refl n) x = x := by
  unfold liftTo
  have h0 : n - n = 0 := Nat.sub_self n
  have h : ∀ (k : Nat) (hk : k = 0) (heq : n + k = n), castStage heq (embIter n k x) = x := by
    intro k hk heq
    subst hk
    rfl
  exact h (n - n) h0 (Nat.add_sub_cancel' (Nat.le_refl n))

private lemma liftTo_step (n m : Nat) (h : n ≤ m) (x : Stage n) :
    liftTo n (m + 1) (Nat.le_succ_of_le h) x = embStage m (liftTo n m h x) := by
  unfold liftTo
  have hsub : m + 1 - n = (m - n) + 1 := Nat.succ_sub h
  have hgen : ∀ (j k : Nat) (hk : j = k + 1) (heq1 : n + j = m + 1)
      (heq2 : n + k = m),
      castStage heq1 (embIter n j x) = embStage m (castStage heq2 (embIter n k x)) := by
    intro j k hk heq1 heq2
    subst hk
    rw [embIter, embStage_cast heq2]
  exact hgen (m + 1 - n) (m - n) hsub (Nat.add_sub_cancel' (Nat.le_succ_of_le h)) (Nat.add_sub_cancel' h)

private lemma liftTo_trans {n m k : Nat} (h1 : n ≤ m) (h2 : m ≤ k) (x : Stage n) :
    liftTo m k h2 (liftTo n m h1 x) = liftTo n k (Nat.le_trans h1 h2) x := by
  induction h2 with
  | refl => exact liftTo_self m (liftTo n m h1 x)
  | @step k' h2' ih =>
    rw [liftTo_step m k' h2', liftTo_step n k' (Nat.le_trans h1 h2'), ih]

private lemma liftTo_injective {n m : Nat} (h : n ≤ m) {x y : Stage n}
    (heq : liftTo n m h x = liftTo n m h y) : x = y :=
  embIter_injective n (m - n) x y (castStage_injective (Nat.add_sub_cancel' h) heq)

private lemma mkV_liftTo (n m : Nat) (h : n ≤ m) (x : Stage n) :
    mkV m (liftTo n m h x) = mkV n x := by
  induction h with
  | refl => rw [liftTo_self]
  | @step k h' ih =>
    rw [liftTo_step n k h', mkV_embStage, ih]

private def vEquiv (a b : Σ n : Nat, Stage n) : Prop :=
  ∃ (m : Nat) (h1 : a.1 ≤ m) (h2 : b.1 ≤ m), liftTo a.1 m h1 a.2 = liftTo b.1 m h2 b.2

private lemma vEquiv_refl (a : Σ n : Nat, Stage n) : vEquiv a a :=
  ⟨a.1, Nat.le_refl _, Nat.le_refl _, rfl⟩

private lemma vEquiv_symm {a b : Σ n : Nat, Stage n} (h : vEquiv a b) : vEquiv b a :=
  let ⟨m, h1, h2, heq⟩ := h
  ⟨m, h2, h1, heq.symm⟩

private lemma vEquiv_trans {a b c : Σ n : Nat, Stage n} (h1 : vEquiv a b) (h2 : vEquiv b c) :
    vEquiv a c := by
  rcases h1 with ⟨m₁, ha1, hb1, heq1⟩
  rcases h2 with ⟨m₂, hb2, hc2, heq2⟩
  let m := max m₁ m₂
  have hm1 : m₁ ≤ m := Nat.le_max_left m₁ m₂
  have hm2 : m₂ ≤ m := Nat.le_max_right m₁ m₂
  refine ⟨m, Nat.le_trans ha1 hm1, Nat.le_trans hc2 hm2, ?_⟩
  have l1 : liftTo a.1 m (Nat.le_trans ha1 hm1) a.2 = liftTo b.1 m (Nat.le_trans hb1 hm1) b.2 := by
    rw [← liftTo_trans ha1 hm1, ← liftTo_trans hb1 hm1, heq1]
  have l2 : liftTo b.1 m (Nat.le_trans hb2 hm2) b.2 = liftTo c.1 m (Nat.le_trans hc2 hm2) c.2 := by
    rw [← liftTo_trans hb2 hm2, ← liftTo_trans hc2 hm2, heq2]
  exact l1.trans l2

private lemma vEquiv_of_step {a b : Σ n : Nat, Stage n} (h : VStep a b) : vEquiv a b := by
  cases h with
  | step n x =>
    exact ⟨n + 1, Nat.le_succ n, Nat.le_refl _, by rw [liftTo_step n n (Nat.le_refl n), liftTo_self, liftTo_self]⟩

private lemma mkV_eq_vEquiv {n₁ n₂ : Nat} {x₁ : Stage n₁} {x₂ : Stage n₂}
    (h : mkV n₁ x₁ = mkV n₂ x₂) : vEquiv ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ := by
  let P : VObj → Prop := Quot.lift (fun a => vEquiv a ⟨n₂, x₂⟩)
    (fun _ _ hab => propext ⟨fun h1 => vEquiv_trans (vEquiv_symm (vEquiv_of_step hab)) h1,
                             fun h1 => vEquiv_trans (vEquiv_of_step hab) h1⟩)
  have hP : P (mkV n₂ x₂) := vEquiv_refl ⟨n₂, x₂⟩
  rw [← h] at hP
  exact hP

private lemma mkV_injective (n : Nat) {x y : Stage n} (h : mkV n x = mkV n y) : x = y := by
  rcases mkV_eq_vEquiv h with ⟨m, h1, _, heq⟩
  exact liftTo_injective h1 heq

private lemma embStage_mem_iff (n : Nat) (x : Stage n) (s : Stage (n + 1)) :
    embStage (n + 1) s (embStage n x) ↔ s x :=
  ⟨fun ⟨u, hu, hsu⟩ => embStage_injective n u x hu ▸ hsu, fun hs => ⟨x, rfl, hs⟩⟩

private lemma liftTo_mem_iff (n m : Nat) (h : n ≤ m) (x : Stage n) (s : Stage (n + 1)) :
    liftTo (n + 1) (m + 1) (Nat.succ_le_succ h) s (liftTo n m h x) ↔ s x := by
  induction h with
  | refl => rw [liftTo_self, liftTo_self]
  | @step k h' ih =>
    rw [liftTo_step (n + 1) (k + 1) (Nat.succ_le_succ h'), liftTo_step n k h',
        embStage_mem_iff k (liftTo n k h' x) (liftTo (n + 1) (k + 1) (Nat.succ_le_succ h') s)]
    exact ih

private lemma liftTo_mem_down (n m : Nat) (h : n ≤ m) (y : Stage m) (s : Stage (n + 1)) :
    liftTo (n + 1) (m + 1) (Nat.succ_le_succ h) s y →
    ∃ x : Stage n, y = liftTo n m h x ∧ s x := by
  induction h with
  | refl =>
    intro hy
    rw [liftTo_self] at hy
    exact ⟨y, (liftTo_self n y).symm, hy⟩
  | @step k h' ih =>
    intro hy
    rw [liftTo_step (n + 1) (k + 1) (Nat.succ_le_succ h')] at hy
    rcases hy with ⟨z, rfl, hz⟩
    rcases ih z hz with ⟨x, rfl, hx⟩
    exact ⟨x, (liftTo_step n k h' x).symm, hx⟩

private lemma memV_mkV_iff (n : Nat) (x : Stage n) (s : Stage (n + 1)) :
    memV (mkV n x) (mkV (n + 1) s) ↔ s x := by
  constructor
  · rintro ⟨m, y, t, h1, h2, hty⟩
    rcases mkV_eq_vEquiv h1 with ⟨k₁, hn1, hm1, heq1⟩
    rcases mkV_eq_vEquiv h2 with ⟨k₂, hn2, hm2, heq2⟩
    let K := max k₁ k₂
    have hnK : n ≤ K := Nat.le_trans hn1 (Nat.le_max_left _ _)
    have hmK : m ≤ K := Nat.le_trans hm1 (Nat.le_max_left _ _)
    have hn1K : n + 1 ≤ K + 1 := Nat.succ_le_succ hnK
    have hm1K : m + 1 ≤ K + 1 := Nat.succ_le_succ hmK
    have hxy : liftTo n K hnK x = liftTo m K hmK y := by
      have hk1 : k₁ ≤ K := Nat.le_max_left _ _
      rw [← liftTo_trans hn1 hk1, ← liftTo_trans hm1 hk1, heq1]
    have hst : liftTo (n + 1) (K + 1) hn1K s = liftTo (m + 1) (K + 1) hm1K t := by
      have hk2 : k₂ ≤ K + 1 := Nat.le_succ_of_le (Nat.le_max_right _ _)
      rw [← liftTo_trans hn2 hk2, ← liftTo_trans hm2 hk2, heq2]
    have hmemK : liftTo (m + 1) (K + 1) hm1K t (liftTo m K hmK y) :=
      (liftTo_mem_iff m K hmK y t).mpr hty
    rw [← hst, ← hxy] at hmemK
    exact (liftTo_mem_iff n K hnK x s).mp hmemK
  · intro hsx
    exact ⟨n, x, s, rfl, rfl, hsx⟩

private lemma memV_of_mkV_succ (n : Nat) (a : VObj) (s : Stage (n + 1))
    (h : memV a (mkV (n + 1) s)) : ∃ x : Stage n, a = mkV n x ∧ s x := by
  rcases h with ⟨m, y, t, rfl, h2, hty⟩
  rcases mkV_eq_vEquiv h2 with ⟨K, hnK, hmK, heq⟩
  let M := max n (max m K)
  have hnM : n ≤ M := Nat.le_max_left _ _
  have hmM : m ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hKM : K ≤ M + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hst : liftTo (n + 1) (M + 1) (Nat.succ_le_succ hnM) s =
      liftTo (m + 1) (M + 1) (Nat.succ_le_succ hmM) t := by
    rw [← liftTo_trans hnK hKM, ← liftTo_trans hmK hKM, heq]
  have hmemM : liftTo (m + 1) (M + 1) (Nat.succ_le_succ hmM) t (liftTo m M hmM y) :=
    (liftTo_mem_iff m M hmM y t).mpr hty
  rw [← hst] at hmemM
  rcases liftTo_mem_down n M hnM (liftTo m M hmM y) s hmemM with ⟨x, hxy, hsx⟩
  refine ⟨x, ?_, hsx⟩
  rw [← mkV_liftTo m M hmM y, hxy, mkV_liftTo n M hnM x]

private lemma memV_zNat_iff (a : VObj) (k : Nat) :
    memV a (zNatV k) ↔ ∃ m : Nat, m + 1 = k ∧ a = zNatV m := by
  have heq : zNatV k = mkV 1 (embStage 0 k) := (mkV_embStage 0 k).symm
  rw [heq]
  constructor
  · intro h
    rcases memV_of_mkV_succ 0 a (embStage 0 k) h with ⟨m, rfl, hm⟩
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact (memV_mkV_iff 0 m (embStage 0 k)).mpr hm

private lemma zNatV_injective {m n : Nat} (h : zNatV m = zNatV n) : m = n :=
  mkV_injective 0 h

private lemma exists_mkV_succ (a : VObj) : ∃ (n : Nat) (s : Stage (n + 1)), a = mkV (n + 1) s := by
  refine Quot.inductionOn a (fun ⟨n, x⟩ => ?_)
  exact ⟨n, embStage n x, (mkV_embStage n x).symm⟩

private lemma zModel_ext : SatisfiesExt ZModel := by
  intro a b h
  rcases exists_mkV_succ a with ⟨n₁, s₁, rfl⟩
  rcases exists_mkV_succ b with ⟨n₂, s₂, rfl⟩
  let m := max n₁ n₂
  have h1 : n₁ ≤ m := Nat.le_max_left _ _
  have h2 : n₂ ≤ m := Nat.le_max_right _ _
  let t₁ : Stage (m + 1) := liftTo (n₁ + 1) (m + 1) (Nat.succ_le_succ h1) s₁
  let t₂ : Stage (m + 1) := liftTo (n₂ + 1) (m + 1) (Nat.succ_le_succ h2) s₂
  have ha : mkV (n₁ + 1) s₁ = mkV (m + 1) t₁ := (mkV_liftTo _ _ _ s₁).symm
  have hb : mkV (n₂ + 1) s₂ = mkV (m + 1) t₂ := (mkV_liftTo _ _ _ s₂).symm
  rw [ha, hb] at h ⊢
  have heq : t₁ = t₂ := by
    funext u
    have hu : memV (mkV m u) (mkV (m + 1) t₁) ↔ memV (mkV m u) (mkV (m + 1) t₂) := h (mkV m u)
    rw [memV_mkV_iff m u t₁, memV_mkV_iff m u t₂] at hu
    exact propext hu
  rw [heq]

private lemma zModel_empty : SatisfiesEmpty ZModel := by
  refine ⟨zNatV 0, fun z hz => ?_⟩
  rcases (memV_zNat_iff z 0).mp hz with ⟨m, hm, _⟩
  exact Nat.succ_ne_zero m hm

private lemma zModel_pairing : SatisfiesPairing ZModel := by
  intro a b
  refine Quot.inductionOn a (fun ⟨n₁, x₁⟩ => Quot.inductionOn b (fun ⟨n₂, x₂⟩ => ?_))
  let m := max n₁ n₂
  have h1 : n₁ ≤ m := Nat.le_max_left _ _
  have h2 : n₂ ≤ m := Nat.le_max_right _ _
  let y₁ := liftTo n₁ m h1 x₁
  let y₂ := liftTo n₂ m h2 x₂
  refine ⟨mkV (m + 1) (fun u => u = y₁ ∨ u = y₂), fun z => ?_⟩
  constructor
  · intro hz
    rcases memV_of_mkV_succ m z _ hz with ⟨u, rfl, hu | hu⟩
    · left; rw [hu, mkV_liftTo]; rfl
    · right; rw [hu, mkV_liftTo]; rfl
  · rintro (rfl | rfl)
    · have : Quot.mk VStep ⟨n₁, x₁⟩ = mkV m y₁ := (mkV_liftTo n₁ m h1 x₁).symm
      rw [this]
      exact (memV_mkV_iff m y₁ _).mpr (Or.inl rfl)
    · have : Quot.mk VStep ⟨n₂, x₂⟩ = mkV m y₂ := (mkV_liftTo n₂ m h2 x₂).symm
      rw [this]
      exact (memV_mkV_iff m y₂ _).mpr (Or.inr rfl)

private lemma memV_rank_le (n : Nat) (z y : VObj) (x : Stage n)
    (hy : y = mkV n x) (hz : memV z y) : ∃ w : Stage n, z = mkV n w := by
  subst hy
  cases n with
  | zero =>
    rcases (memV_zNat_iff z x).mp hz with ⟨m, _, rfl⟩
    exact ⟨m, rfl⟩
  | succ k =>
    rcases memV_of_mkV_succ k z x hz with ⟨w, rfl, _⟩
    exact ⟨embStage k w, (mkV_embStage k w).symm⟩

private lemma zModel_union : SatisfiesUnion ZModel := by
  intro a
  rcases exists_mkV_succ a with ⟨n, s, rfl⟩
  refine ⟨mkV (n + 1) (fun w : Stage n => ∃ y : VObj, memV y (mkV (n + 1) s) ∧ memV (mkV n w) y), fun z => ?_⟩
  constructor
  · intro hz
    rcases memV_of_mkV_succ n z _ hz with ⟨w, rfl, hy⟩
    exact hy
  · rintro ⟨y, hya, hzy⟩
    rcases memV_of_mkV_succ n y s hya with ⟨u, rfl, hsu⟩
    rcases memV_rank_le n z (mkV n u) u rfl hzy with ⟨w, rfl⟩
    exact (memV_mkV_iff n w _).mpr ⟨mkV n u, (memV_mkV_iff n u s).mpr hsu, hzy⟩

private lemma zModel_powerSet : SatisfiesPowerSet ZModel := by
  intro a
  rcases exists_mkV_succ a with ⟨n, s, rfl⟩
  refine ⟨mkV (n + 2) (fun t : Stage (n + 1) => ∀ u : Stage n, t u → s u), fun z => ?_⟩
  constructor
  · intro hz u huz
    rcases memV_of_mkV_succ (n + 1) z _ hz with ⟨t, rfl, hts⟩
    rcases memV_of_mkV_succ n u t huz with ⟨w, rfl, htw⟩
    exact (memV_mkV_iff n w s).mpr (hts w htw)
  · intro hsub
    let t : Stage (n + 1) := fun w => memV (mkV n w) z
    have hzeq : z = mkV (n + 1) t := by
      apply zModel_ext
      intro u
      constructor
      · intro huz
        rcases memV_of_mkV_succ n u s (hsub u huz) with ⟨w, rfl, _⟩
        exact (memV_mkV_iff n w t).mpr huz
      · intro hut
        rcases memV_of_mkV_succ n u t hut with ⟨w, rfl, htw⟩
        exact htw
    rw [hzeq]
    apply (memV_mkV_iff (n + 1) t _).mpr
    intro w htw
    exact (memV_mkV_iff n w s).mp (hsub (mkV n w) htw)

private lemma memV_omega_iff (a : VObj) : memV a omegaV ↔ ∃ n : Nat, a = zNatV n := by
  constructor
  · intro h
    rcases memV_of_mkV_succ 0 a (fun _ => True) h with ⟨n, rfl, _⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact (memV_mkV_iff 0 n (fun _ => True)).mpr trivial

private lemma zModel_infinity : SatisfiesInfinity ZModel := by
  refine ⟨omegaV, ⟨zNatV 0, (memV_omega_iff _).mpr ⟨0, rfl⟩, fun z hz => ?_⟩, ?_⟩
  · rcases (memV_zNat_iff z 0).mp hz with ⟨m, hm, _⟩
    exact Nat.succ_ne_zero m hm
  · intro x hx
    rcases (memV_omega_iff x).mp hx with ⟨n, rfl⟩
    refine ⟨zNatV (n + 1), (memV_omega_iff _).mpr ⟨n + 1, rfl⟩, fun (z : VObj) => ?_⟩
    change memV z (zNatV (n + 1)) ↔ z = zNatV n
    rw [memV_zNat_iff]
    exact ⟨fun ⟨m, hm, hz⟩ => by have : m = n := Nat.succ.inj hm; subst this; exact hz,
           fun hz => ⟨n, rfl, hz⟩⟩

private lemma zModel_fullSep : SatisfiesFullSep ZModel := by
  intro φ ρ b
  rcases exists_mkV_succ b with ⟨n, s, rfl⟩
  refine ⟨mkV (n + 1) (fun u => s u ∧ Sat ZModel (extendEnv ρ (mkV n u)) φ), fun x => ?_⟩
  constructor
  · intro hx
    rcases memV_of_mkV_succ n x _ hx with ⟨u, rfl, hsu, hsat⟩
    exact ⟨(memV_mkV_iff n u s).mpr hsu, hsat⟩
  · rintro ⟨hxb, hsat⟩
    rcases memV_of_mkV_succ n x s hxb with ⟨u, rfl, hsu⟩
    exact (memV_mkV_iff n u _).mpr ⟨hsu, hsat⟩

/-! ## Section 3: Countable Proper Class `IterPowOmega` and Failure of Replacement in `ZModel` -/

private def hasRankLe (n : Nat) (v : VObj) : Prop :=
  ∃ x : Stage n, v = mkV n x

private def iterPowStage : (k : Nat) → Stage (k + 1)
  | 0 => fun _ => True
  | k + 1 => fun t => ∀ u : Stage k, t u → iterPowStage k u

private def iterPowV (k : Nat) : VObj := mkV (k + 1) (iterPowStage k)

private lemma iterPowV_step_spec (k : Nat) (z : VObj) :
    memV z (iterPowV (k + 1)) ↔ ∀ u : VObj, memV u z → memV u (iterPowV k) := by
  constructor
  · intro hz u huz
    rcases memV_of_mkV_succ (k + 1) z (iterPowStage (k + 1)) hz with ⟨t, rfl, hts⟩
    rcases memV_of_mkV_succ k u t huz with ⟨w, rfl, htw⟩
    exact (memV_mkV_iff k w (iterPowStage k)).mpr (hts w htw)
  · intro hsub
    let t : Stage (k + 1) := fun w => memV (mkV k w) z
    have hzeq : z = mkV (k + 1) t := by
      apply zModel_ext
      intro u
      constructor
      · intro huz
        rcases memV_of_mkV_succ k u (iterPowStage k) (hsub u huz) with ⟨w, rfl, _⟩
        exact (memV_mkV_iff k w t).mpr huz
      · intro hut
        rcases memV_of_mkV_succ k u t hut with ⟨w, rfl, htw⟩
        exact htw
    rw [hzeq]
    apply (memV_mkV_iff (k + 1) t (iterPowStage (k + 1))).mpr
    intro w htw
    exact (memV_mkV_iff k w (iterPowStage k)).mp (hsub (mkV k w) htw)

private lemma iterPowOmega_iff (v : VObj) : IterPowOmega v ↔ ∃ k : Nat, v = iterPowV k := by
  constructor
  · intro h
    induction h with
    | base => exact ⟨0, rfl⟩
    | @step a p _ hp ih =>
      rcases ih with ⟨k, rfl⟩
      refine ⟨k + 1, zModel_ext p (iterPowV (k + 1)) (fun z => ?_)⟩
      change memV z p ↔ memV z (iterPowV (k + 1))
      rw [hp z, iterPowV_step_spec k z]
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact IterPowOmega.base
    | succ k ih => exact IterPowOmega.step ih (iterPowV_step_spec k)

private lemma not_hasRankLe_zero_omega : ¬ hasRankLe 0 omegaV := by
  rintro ⟨m, hm⟩
  have h0 : memV (zNatV 0) (zNatV m) := by
    change memV (zNatV 0) (mkV 0 m); rw [← hm]; exact (memV_omega_iff _).mpr ⟨0, rfl⟩
  have h1 : memV (zNatV 1) (zNatV m) := by
    change memV (zNatV 1) (mkV 0 m); rw [← hm]; exact (memV_omega_iff _).mpr ⟨1, rfl⟩
  rcases (memV_zNat_iff _ m).mp h0 with ⟨a, ha, ha0⟩
  rcases (memV_zNat_iff _ m).mp h1 with ⟨b, hb, hb1⟩
  have ha' : a = 0 := (zNatV_injective ha0).symm
  have hb' : b = 1 := (zNatV_injective hb1).symm
  omega

private lemma iterPowV_not_hasRankLe : ∀ k : Nat, ¬ hasRankLe k (iterPowV k)
  | 0 => not_hasRankLe_zero_omega
  | k + 1 => fun ⟨s, hs⟩ => by
      have hmem : memV (iterPowV k) (iterPowV (k + 1)) :=
        (iterPowV_step_spec k (iterPowV k)).mpr (fun _ h => h)
      rw [hs] at hmem
      rcases memV_of_mkV_succ k (iterPowV k) s hmem with ⟨x, hx, _⟩
      exact iterPowV_not_hasRankLe k ⟨x, hx⟩

private lemma iterPowOmega_not_bounded : ¬ IsBoundedClass ZModel IterPowOmega := by
  rintro ⟨b, hb⟩
  rcases exists_mkV_succ b with ⟨n, s, rfl⟩
  have hmem : memV (iterPowV n) (mkV (n + 1) s) :=
    hb (iterPowV n) ((iterPowOmega_iff _).mpr ⟨n, rfl⟩)
  rcases memV_of_mkV_succ n (iterPowV n) s hmem with ⟨x, hx, _⟩
  exact iterPowV_not_hasRankLe n ⟨x, hx⟩

private lemma iterPowOmega_not_set : ¬ IsSet ZModel IterPowOmega :=
  fun ⟨s, hs⟩ => iterPowOmega_not_bounded ⟨s, fun x hx => (hs x).mpr hx⟩

private lemma zModel_unionBin (a b : VObj) :
    ∃ u : VObj, ∀ z : VObj, memV z u ↔ memV z a ∨ memV z b := by
  rcases zModel_pairing a b with ⟨p, hp⟩
  rcases zModel_union p with ⟨u, hu⟩
  refine ⟨u, fun z => ?_⟩
  change ZModel.mem z u ↔ memV z a ∨ memV z b
  rw [hu z]
  constructor
  · rintro ⟨y, hyp, hzy⟩
    rcases (hp y).mp hyp with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr hzy
  · rintro (h | h)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), h⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), h⟩

private lemma zModel_single (a : VObj) : ∃ s : VObj, ∀ z : VObj, memV z s ↔ z = a := by
  rcases zModel_pairing a a with ⟨s, hs⟩
  exact ⟨s, fun z => (hs z).trans ⟨fun h => h.elim id id, Or.inl⟩⟩

private lemma exists_fin_chain_iterPow :
    ∀ k : Nat, ∃ c : VObj, ∀ y : VObj, memV y c ↔ ∃ j : Nat, j ≤ k ∧ y = iterPowV j
  | 0 => by
      rcases zModel_single (iterPowV 0) with ⟨c, hc⟩
      refine ⟨c, fun y => (hc y).trans ?_⟩
      exact ⟨fun h => ⟨0, Nat.le_refl 0, h⟩, fun ⟨j, hj, hy⟩ => by have hj0 : j = 0 := by omega
                                                                   subst hj0; exact hy⟩
  | k + 1 => by
      rcases exists_fin_chain_iterPow k with ⟨c, hc⟩
      rcases zModel_single (iterPowV (k + 1)) with ⟨s, hs⟩
      rcases zModel_unionBin c s with ⟨u, hu⟩
      refine ⟨u, fun y => ?_⟩
      rw [hu y, hc y, hs y]
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
        · exact ⟨k + 1, Nat.le_refl _, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases hjk : j ≤ k
        · exact Or.inl ⟨j, hjk, rfl⟩
        · have : j = k + 1 := by omega
          subst this
          exact Or.inr rfl

private lemma memV_rank_strict {a b : VObj} (n : Nat) (hb : hasRankLe (n + 1) b) (h : memV a b) :
    hasRankLe n a := by
  rcases hb with ⟨s, rfl⟩
  rcases memV_of_mkV_succ n a s h with ⟨x, rfl, _⟩
  exact ⟨x, rfl⟩

private lemma powSet_rank_strict {z y : VObj}
    (hpow : ∀ u : VObj, memV u y ↔ ∀ v : VObj, memV v u → memV v z)
    (n : Nat) (hy : hasRankLe (n + 1) y) : hasRankLe n z :=
  memV_rank_strict n hy ((hpow z).mpr (fun _ h => h))

private lemma iterPow_chain_sound (c : VObj)
    (hclosed : ∀ y : VObj, memV y c →
      y = omegaV ∨ ∃ z : VObj, memV z c ∧ ∀ u : VObj, memV u y ↔ ∀ v : VObj, memV v u → memV v z) :
    ∀ (n : Nat) (y : VObj), hasRankLe n y → memV y c → IterPowOmega y := by
  intro n
  induction n with
  | zero =>
    intro y hy hyc
    rcases hclosed y hyc with rfl | ⟨z, hzc, hpow⟩
    · exact IterPowOmega.base
    · rcases hy with ⟨m, rfl⟩
      have hz0 : memV (zNatV 0) (zNatV m) :=
        (hpow (zNatV 0)).mpr (fun v hv => by
          rcases (memV_zNat_iff v 0).mp hv with ⟨r, hr, _⟩
          exact absurd hr (Nat.succ_ne_zero r))
      rcases (memV_zNat_iff _ m).mp hz0 with ⟨r, hr, hr0⟩
      have hr' : r = 0 := (zNatV_injective hr0).symm
      have hm1 : m = 1 := by rw [← hr, hr']
      subst hm1
      have hzm : memV z (zNatV 1) := (hpow z).mpr (fun _ h => h)
      rcases (memV_zNat_iff z 1).mp hzm with ⟨r', hr', rfl⟩
      have hr'' : r' = 0 := by omega
      subst hr''
      rcases hclosed (zNatV 0) hzc with hω | ⟨z', _, hpow'⟩
      · exact absurd ⟨0, hω.symm⟩ not_hasRankLe_zero_omega
      · have h0in0 : memV (zNatV 0) (zNatV 0) :=
          (hpow' (zNatV 0)).mpr (fun v hv => by
            rcases (memV_zNat_iff v 0).mp hv with ⟨k, hk, _⟩
            exact absurd hk (Nat.succ_ne_zero k))
        rcases (memV_zNat_iff _ 0).mp h0in0 with ⟨k, hk, _⟩
        exact absurd hk (Nat.succ_ne_zero k)
  | succ n ih =>
    intro y hy hyc
    rcases hclosed y hyc with rfl | ⟨z, hzc, hpow⟩
    · exact IterPowOmega.base
    · exact IterPowOmega.step (ih z (powSet_rank_strict hpow n hy) hzc) hpow

private def isPowForm (yIdx zIdx : Nat) : SetForm :=
  .all (.and
    (.imp (.mem 0 (yIdx + 1)) (.ball 0 (.mem 0 (zIdx + 2))))
    (.imp (.ball 0 (.mem 0 (zIdx + 2))) (.mem 0 (yIdx + 1))))

private lemma sat_isPowForm (ρ : Nat → ZModel.Dom) (yIdx zIdx : Nat) :
    Sat ZModel ρ (isPowForm yIdx zIdx) ↔
      ∀ u : VObj, memV u (ρ yIdx) ↔ ∀ v : VObj, memV v u → memV v (ρ zIdx) := by
  simp only [isPowForm, Sat, extendEnv, ZModel]
  exact ⟨fun h u => ⟨(h u).1, (h u).2⟩, fun h u => ⟨(h u).mp, (h u).mpr⟩⟩

private def iterPowFormula : SetForm :=
  .ex (.and (.mem 2 0) (.and (.mem 1 0)
    (.ball 0 (.or (.eq 0 3) (.bex 1 (isPowForm 1 0))))))

private lemma iterPowOmega_definable : IsDefinableClass ZModel IterPowOmega := by
  refine ⟨iterPowFormula, fun _ => omegaV, fun x => ?_⟩
  simp only [iterPowFormula, Sat, sat_isPowForm, extendEnv]; dsimp only [ZModel]
  constructor
  · intro hx
    rcases (iterPowOmega_iff x).mp hx with ⟨k, rfl⟩
    rcases exists_fin_chain_iterPow k with ⟨c, hc⟩
    refine ⟨c, (hc omegaV).mpr ⟨0, Nat.zero_le k, rfl⟩, (hc (iterPowV k)).mpr ⟨k, Nat.le_refl k, rfl⟩, ?_⟩
    intro y hy
    rcases (hc y).mp hy with ⟨j, hj, rfl⟩
    cases j with
    | zero => exact Or.inl rfl
    | succ r =>
      refine Or.inr ⟨iterPowV r, (hc (iterPowV r)).mpr ⟨r, Nat.le_of_succ_le hj, rfl⟩, iterPowV_step_spec r⟩
  · rintro ⟨c, _, hxc, hclosed⟩
    have hrank : ∃ n : Nat, hasRankLe n x := Quot.inductionOn x (fun ⟨n, u⟩ => ⟨n, u, rfl⟩)
    rcases hrank with ⟨n, hn⟩
    exact iterPow_chain_sound c hclosed n x hn hxc

private def isSingleForm (s a : Nat) : SetForm :=
  .all (.and (.imp (.mem 0 (s + 1)) (.eq 0 (a + 1)))
             (.imp (.eq 0 (a + 1)) (.mem 0 (s + 1))))

private def isPairForm (p a b : Nat) : SetForm :=
  .all (.and (.imp (.mem 0 (p + 1)) (.or (.eq 0 (a + 1)) (.eq 0 (b + 1))))
             (.imp (.or (.eq 0 (a + 1)) (.eq 0 (b + 1))) (.mem 0 (p + 1))))

private def isKPairForm (q a b : Nat) : SetForm :=
  .ex (.ex (.and (isSingleForm 1 (a + 2))
    (.and (isPairForm 0 (a + 2) (b + 2))
          (isPairForm (q + 2) 1 0))))

private def isEmptyForm (e : Nat) : SetForm :=
  .all (.imp (.mem 0 (e + 1)) .bot)

private lemma sat_isSingleForm (ρ : Nat → ZModel.Dom) (s a : Nat) :
    Sat ZModel ρ (isSingleForm s a) ↔ ∀ u : VObj, memV u (ρ s) ↔ u = ρ a := by
  simp only [isSingleForm, Sat, extendEnv, ZModel]
  exact ⟨fun h u => ⟨(h u).1, (h u).2⟩, fun h u => ⟨(h u).mp, (h u).mpr⟩⟩

private lemma sat_isPairForm (ρ : Nat → ZModel.Dom) (p a b : Nat) :
    Sat ZModel ρ (isPairForm p a b) ↔ ∀ u : VObj, memV u (ρ p) ↔ u = ρ a ∨ u = ρ b := by
  simp only [isPairForm, Sat, extendEnv, ZModel]
  exact ⟨fun h u => ⟨(h u).1, (h u).2⟩, fun h u => ⟨(h u).mp, (h u).mpr⟩⟩

private lemma sat_isKPairForm (ρ : Nat → ZModel.Dom) (q a b : Nat) :
    Sat ZModel ρ (isKPairForm q a b) ↔
      ∃ s p : VObj, (∀ u, memV u s ↔ u = ρ a) ∧
        (∀ u, memV u p ↔ u = ρ a ∨ u = ρ b) ∧
        (∀ u, memV u (ρ q) ↔ u = s ∨ u = p) := by
  simp only [isKPairForm, Sat, sat_isSingleForm, sat_isPairForm, extendEnv]
  exact Iff.rfl

private lemma sat_isEmptyForm (ρ : Nat → ZModel.Dom) (e : Nat) :
    Sat ZModel ρ (isEmptyForm e) ↔ ∀ u : VObj, ¬ memV u (ρ e) := by
  simp only [isEmptyForm, Sat, extendEnv, ZModel]

private lemma kpair_exists (a b : VObj) :
    ∃ q : VObj, ∃ s p : VObj,
      (∀ u, memV u s ↔ u = a) ∧
      (∀ u, memV u p ↔ u = a ∨ u = b) ∧
      (∀ u, memV u q ↔ u = s ∨ u = p) := by
  rcases zModel_single a with ⟨s, hs⟩
  rcases zModel_pairing a b with ⟨p, hp⟩
  rcases zModel_pairing s p with ⟨q, hq⟩
  exact ⟨q, s, p, hs, hp, hq⟩

private lemma kpair_inj {q a₁ b₁ a₂ b₂ : VObj}
    (h1 : ∃ s₁ p₁ : VObj, (∀ u, memV u s₁ ↔ u = a₁) ∧ (∀ u, memV u p₁ ↔ u = a₁ ∨ u = b₁) ∧
      (∀ u, memV u q ↔ u = s₁ ∨ u = p₁))
    (h2 : ∃ s₂ p₂ : VObj, (∀ u, memV u s₂ ↔ u = a₂) ∧ (∀ u, memV u p₂ ↔ u = a₂ ∨ u = b₂) ∧
      (∀ u, memV u q ↔ u = s₂ ∨ u = p₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h1 with ⟨s₁, p₁, hs₁, hp₁, hq₁⟩
  rcases h2 with ⟨s₂, p₂, hs₂, hp₂, hq₂⟩
  have ha12 : a₁ = a₂ := by
    rcases (hq₂ s₁).mp ((hq₁ s₁).mpr (Or.inl rfl)) with rfl | rfl
    · exact (hs₂ a₁).mp ((hs₁ a₁).mpr rfl)
    · exact ((hs₁ a₂).mp ((hp₂ a₂).mpr (Or.inl rfl))).symm
  subst ha12
  have hs12 : s₁ = s₂ := zModel_ext s₁ s₂ (fun u => (hs₁ u).trans (hs₂ u).symm)
  subst hs12
  refine ⟨rfl, ?_⟩
  by_cases hab : a₁ = b₁
  · subst hab
    have hp1s : p₁ = s₁ := zModel_ext p₁ s₁ (fun u => (hp₁ u).trans ⟨fun h => (hs₁ u).mpr (h.elim id id), fun h => Or.inl ((hs₁ u).mp h)⟩)
    have hp2s : p₂ = s₁ := by
      rcases (hq₁ p₂).mp ((hq₂ p₂).mpr (Or.inr rfl)) with h | h
      · exact h
      · exact h.trans hp1s
    rw [hp2s] at hp₂
    exact ((hs₁ b₂).mp ((hp₂ b₂).mpr (Or.inr rfl))).symm
  · have hp1ne : p₁ ≠ s₁ := fun heq => hab (((hs₁ b₁).mp (heq ▸ (hp₁ b₁).mpr (Or.inr rfl))).symm)
    have hp12 : p₁ = p₂ := by
      rcases (hq₂ p₁).mp ((hq₁ p₁).mpr (Or.inr rfl)) with h | h
      · exact absurd h hp1ne
      · exact h
    subst hp12
    rcases (hp₂ b₁).mp ((hp₁ b₁).mpr (Or.inr rfl)) with h | h
    · exact absurd h.symm hab
    · exact h

private def iterPowGraphFormula : SetForm :=
  .ex (.and
    (.bex 0 (isKPairForm 0 3 2))
    (.ball 0 (.ex (.ex (.and (isKPairForm 2 1 0)
      (.or (.and (isEmptyForm 1) (.eq 0 6))
           (.bex 3 (.ex (.ex (.and (isKPairForm 2 1 0)
             (.and (isSingleForm 4 1) (isPowForm 3 0))))))))))))

private lemma exists_kpair_chain :
    ∀ k : Nat, ∃ c : VObj, ∀ q : VObj, memV q c ↔
      ∃ j : Nat, j ≤ k ∧ ∃ s p : VObj,
        (∀ u, memV u s ↔ u = zNatV j) ∧
        (∀ u, memV u p ↔ u = zNatV j ∨ u = iterPowV j) ∧
        (∀ u, memV u q ↔ u = s ∨ u = p)
  | 0 => by
      rcases kpair_exists (zNatV 0) (iterPowV 0) with ⟨q₀, s₀, p₀, hs₀, hp₀, hq₀⟩
      rcases zModel_single q₀ with ⟨c, hc⟩
      refine ⟨c, fun q => ?_⟩
      rw [hc q]
      constructor
      · rintro rfl; exact ⟨0, Nat.le_refl 0, s₀, p₀, hs₀, hp₀, hq₀⟩
      · rintro ⟨j, hj, s, p, hs, hp, hq⟩
        have hj0 : j = 0 := by omega
        subst hj0
        have hss : s = s₀ := zModel_ext s s₀ (fun u => (hs u).trans (hs₀ u).symm)
        have hpp : p = p₀ := zModel_ext p p₀ (fun u => (hp u).trans (hp₀ u).symm)
        subst hss; subst hpp
        exact zModel_ext q q₀ (fun u => (hq u).trans (hq₀ u).symm)
  | k + 1 => by
      rcases exists_kpair_chain k with ⟨c, hc⟩
      rcases kpair_exists (zNatV (k + 1)) (iterPowV (k + 1)) with ⟨q₁, s₁, p₁, hs₁, hp₁, hq₁⟩
      rcases zModel_single q₁ with ⟨s, hs⟩
      rcases zModel_unionBin c s with ⟨u, hu⟩
      refine ⟨u, fun q => ?_⟩
      rw [hu q, hc q, hs q]
      constructor
      · rintro (⟨j, hj, hkp⟩ | rfl)
        · exact ⟨j, Nat.le_succ_of_le hj, hkp⟩
        · exact ⟨k + 1, Nat.le_refl _, s₁, p₁, hs₁, hp₁, hq₁⟩
      · rintro ⟨j, hj, s', p', hs', hp', hq'⟩
        by_cases hjk : j ≤ k
        · exact Or.inl ⟨j, hjk, s', p', hs', hp', hq'⟩
        · have hjeq : j = k + 1 := by omega
          subst hjeq
          have hss : s' = s₁ := zModel_ext s' s₁ (fun u => (hs' u).trans (hs₁ u).symm)
          have hpp : p' = p₁ := zModel_ext p' p₁ (fun u => (hp' u).trans (hp₁ u).symm)
          subst hss; subst hpp
          exact Or.inr (zModel_ext q q₁ (fun u => (hq' u).trans (hq₁ u).symm))

private lemma kpair_chain_sound (c : VObj)
    (hclosed : ∀ q : VObj, memV q c → ∃ k z : VObj,
      (∃ s p : VObj, (∀ u, memV u s ↔ u = k) ∧ (∀ u, memV u p ↔ u = k ∨ u = z) ∧
        (∀ u, memV u q ↔ u = s ∨ u = p)) ∧
      (((∀ u, ¬ memV u k) ∧ z = omegaV) ∨
        ∃ q' : VObj, memV q' c ∧ ∃ k' z' : VObj,
          (∃ s' p' : VObj, (∀ u, memV u s' ↔ u = k') ∧ (∀ u, memV u p' ↔ u = k' ∨ u = z') ∧
            (∀ u, memV u q' ↔ u = s' ∨ u = p')) ∧
          (∀ u, memV u k ↔ u = k') ∧
          (∀ u, memV u z ↔ ∀ v, memV v u → memV v z'))) :
    ∀ (n : Nat) (q z : VObj), memV q c →
      (∃ s p : VObj, (∀ u, memV u s ↔ u = zNatV n) ∧ (∀ u, memV u p ↔ u = zNatV n ∨ u = z) ∧
        (∀ u, memV u q ↔ u = s ∨ u = p)) →
      z = iterPowV n := by
  intro n
  induction n with
  | zero =>
    intro q z hqc hkp
    rcases hclosed q hqc with ⟨k, z₀, hkp₀, hbase | hstep⟩
    · rcases kpair_inj hkp hkp₀ with ⟨rfl, rfl⟩
      exact hbase.2
    · rcases kpair_inj hkp hkp₀ with ⟨rfl, rfl⟩
      rcases hstep with ⟨_, _, k', _, _, hsing, _⟩
      have hmem : memV k' (zNatV 0) := (hsing k').mpr rfl
      rcases (memV_zNat_iff k' 0).mp hmem with ⟨m, hm, _⟩
      exact absurd hm (Nat.succ_ne_zero m)
  | succ n ih =>
    intro q z hqc hkp
    rcases hclosed q hqc with ⟨k, z₀, hkp₀, hbase | hstep⟩
    · rcases kpair_inj hkp hkp₀ with ⟨rfl, rfl⟩
      exact absurd ((memV_zNat_iff (zNatV n) (n + 1)).mpr ⟨n, rfl, rfl⟩) (hbase.1 (zNatV n))
    · rcases kpair_inj hkp hkp₀ with ⟨rfl, rfl⟩
      rcases hstep with ⟨q', hq'c, k', z', hkp', hsing, hpow⟩
      have hk' : k' = zNatV n := by
        have hmem := (hsing k').mpr rfl
        rcases (memV_zNat_iff k' (n + 1)).mp hmem with ⟨m, hm, hmeq⟩
        have : m = n := Nat.succ.inj hm
        subst this
        exact hmeq
      subst hk'
      have hz' : z' = iterPowV n := ih q' z' hq'c hkp'
      subst hz'
      exact zModel_ext z (iterPowV (n + 1)) (fun u => (hpow u).trans (iterPowV_step_spec n u).symm)

private lemma sat_iterPowGraph (n : Nat) (y : VObj) :
    Sat ZModel (extendEnv (extendEnv (fun _ => omegaV) (zNatV n)) y) iterPowGraphFormula ↔
      y = iterPowV n := by
  simp only [iterPowGraphFormula, Sat, sat_isKPairForm, sat_isEmptyForm,
    sat_isSingleForm, sat_isPowForm, extendEnv]
  dsimp only [ZModel]
  constructor
  · rintro ⟨c, ⟨q, hqc, hkp⟩, hclosed⟩
    exact kpair_chain_sound c hclosed n q y hqc hkp
  · rintro rfl
    rcases exists_kpair_chain n with ⟨c, hc⟩
    rcases kpair_exists (zNatV n) (iterPowV n) with ⟨qn, sn, pn, hsn, hpn, hqn⟩
    refine ⟨c, ⟨qn, (hc qn).mpr ⟨n, Nat.le_refl n, sn, pn, hsn, hpn, hqn⟩, sn, pn, hsn, hpn, hqn⟩, ?_⟩
    intro q hqc
    rcases (hc q).mp hqc with ⟨j, hj, s, p, hs, hp, hq⟩
    refine ⟨zNatV j, iterPowV j, ⟨s, p, hs, hp, hq⟩, ?_⟩
    cases j with
    | zero =>
      left
      refine ⟨fun u hu => ?_, rfl⟩
      rcases (memV_zNat_iff u 0).mp hu with ⟨m, hm, _⟩
      exact Nat.succ_ne_zero m hm
    | succ r =>
      right
      rcases kpair_exists (zNatV r) (iterPowV r) with ⟨qr, sr, pr, hsr, hpr, hqr⟩
      refine ⟨qr, (hc qr).mpr ⟨r, Nat.le_of_succ_le hj, sr, pr, hsr, hpr, hqr⟩,
        zNatV r, iterPowV r, ⟨sr, pr, hsr, hpr, hqr⟩, ?_, iterPowV_step_spec r⟩
      intro u
      rw [memV_zNat_iff]
      exact ⟨fun ⟨m, hm, hu⟩ => by have : m = r := Nat.succ.inj hm; subst this; exact hu,
             fun hu => ⟨r, rfl, hu⟩⟩

private lemma zModel_not_replacement : ¬ SatisfiesReplacement ZModel := by
  intro hRep
  have hfun : ∀ x : VObj, memV x omegaV →
      ∃ y : VObj, Sat ZModel (extendEnv (extendEnv (fun _ => omegaV) x) y) iterPowGraphFormula ∧
        ∀ y' : VObj, Sat ZModel (extendEnv (extendEnv (fun _ => omegaV) x) y') iterPowGraphFormula → y' = y := by
    intro x hx
    rcases (memV_omega_iff x).mp hx with ⟨n, rfl⟩
    refine ⟨iterPowV n, (sat_iterPowGraph n (iterPowV n)).mpr rfl, fun y' hy' => (sat_iterPowGraph n y').mp hy'⟩
  rcases hRep iterPowGraphFormula (fun _ => omegaV) omegaV hfun with ⟨b, hb⟩
  apply iterPowOmega_not_set
  refine ⟨b, fun (y : VObj) => ?_⟩
  change memV y b ↔ IterPowOmega y
  have hby : memV y b ↔ ∃ x : VObj, memV x omegaV ∧ Sat ZModel (extendEnv (extendEnv (fun _ => omegaV) x) y) iterPowGraphFormula := hb y
  rw [hby, iterPowOmega_iff]
  constructor
  · rintro ⟨x, hxo, hsat⟩
    rcases (memV_omega_iff x).mp hxo with ⟨n, rfl⟩
    exact ⟨n, (sat_iterPowGraph n y).mp hsat⟩
  · rintro ⟨n, rfl⟩
    exact ⟨zNatV n, (memV_omega_iff _).mpr ⟨n, rfl⟩, (sat_iterPowGraph n (iterPowV n)).mpr rfl⟩

/-! ## Section 4: Bounded Zermelo Model `BZModel` -/

private lemma memV_cofinOmega_iff (a : VObj) (N : Nat) :
    memV a (cofinOmegaV N) ↔ ∃ n : Nat, N ≤ n ∧ a = zNatV n := by
  constructor
  · intro h
    rcases memV_of_mkV_succ 0 a (fun n => N ≤ n) h with ⟨n, rfl, hn⟩
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact (memV_mkV_iff 0 n (fun n => N ≤ n)).mpr hn

private def pairNatV (k m : Nat) : VObj := mkV 1 (pairNatStage1 k m)

private lemma memV_pairNatV_iff (a : VObj) (k m : Nat) :
    memV a (pairNatV k m) ↔ a = zNatV (2 * k) ∨ a = zNatV m := by
  constructor
  · intro h
    rcases memV_of_mkV_succ 0 a (pairNatStage1 k m) h with ⟨u, rfl, hu | hu⟩
    · exact Or.inl (congrArg zNatV hu)
    · exact Or.inr (congrArg zNatV hu)
  · rintro (rfl | rfl)
    · exact (memV_mkV_iff 0 (2 * k) (pairNatStage1 k m)).mpr (Or.inl rfl)
    · exact (memV_mkV_iff 0 m (pairNatStage1 k m)).mpr (Or.inr rfl)

private lemma memV_cofinWV_iff (a : VObj) (k N : Nat) :
    memV a (cofinWV k N) ↔ ∃ m : Nat, 2 * k < m ∧ N ≤ m ∧ a = pairNatV k m := by
  constructor
  · intro h
    rcases memV_of_mkV_succ 1 a _ h with ⟨s, rfl, m, hlt, hge, rfl⟩
    exact ⟨m, hlt, hge, rfl⟩
  · rintro ⟨m, hlt, hge, rfl⟩
    exact (memV_mkV_iff 1 (pairNatStage1 k m) _).mpr ⟨m, hlt, hge, rfl⟩

private lemma pairNatV_inBZ (k m : Nat) : InBZ (pairNatV k m) := by
  rcases zModel_single (zNatV (2 * k)) with ⟨s₁, hs₁⟩
  rcases zModel_single (zNatV m) with ⟨s₂, hs₂⟩
  exact InBZ.union (InBZ.single (InBZ.zNat (2 * k)) hs₁) (InBZ.single (InBZ.zNat m) hs₂)
    (fun z => by rw [memV_pairNatV_iff, hs₁, hs₂])

private lemma inBZ_transitive {a b : VObj} (hb : InBZ b) (hab : memV a b) : InBZ a := by
  induction hb generalizing a with
  | zNat n =>
    rcases (memV_zNat_iff a n).mp hab with ⟨m, _, rfl⟩
    exact InBZ.zNat m
  | cofinOmega N =>
    rcases (memV_cofinOmega_iff a N).mp hab with ⟨n, _, rfl⟩
    exact InBZ.zNat n
  | cofinW k N =>
    rcases (memV_cofinWV_iff a k N).mp hab with ⟨m, _, _, rfl⟩
    exact pairNatV_inBZ k m
  | single ha hs _ =>
    rw [(hs a).mp hab]; exact ha
  | union _ _ hu iha ihb =>
    rcases (hu a).mp hab with h | h
    · exact iha h
    · exact ihb h

private lemma bzModel_ext : SatisfiesExt BZModel := by
  intro a b h
  apply Subtype.ext
  apply zModel_ext
  intro z
  exact ⟨fun hza => (h ⟨z, inBZ_transitive a.property hza⟩).mp hza,
         fun hzb => (h ⟨z, inBZ_transitive b.property hzb⟩).mpr hzb⟩

private lemma bzModel_empty : SatisfiesEmpty BZModel := by
  refine ⟨⟨zNatV 0, InBZ.zNat 0⟩, fun z hz => ?_⟩
  rcases (memV_zNat_iff z.val 0).mp hz with ⟨m, hm, _⟩
  exact Nat.succ_ne_zero m hm

private lemma bzModel_pairing : SatisfiesPairing BZModel := by
  intro a b
  rcases zModel_single a.val with ⟨sa, hsa⟩
  rcases zModel_single b.val with ⟨sb, hsb⟩
  rcases zModel_unionBin sa sb with ⟨p, hp⟩
  refine ⟨⟨p, InBZ.union (InBZ.single a.property hsa) (InBZ.single b.property hsb) hp⟩, fun z => ?_⟩
  change memV z.val p ↔ z = a ∨ z = b
  rw [hp z.val, hsa z.val, hsb z.val]
  exact ⟨fun h => h.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e)),
         fun h => h.elim (fun e => Or.inl (congrArg Subtype.val e)) (fun e => Or.inr (congrArg Subtype.val e))⟩

private lemma inBZ_bigUnion {a : VObj} (ha : InBZ a) :
    ∃ u : VObj, InBZ u ∧ ∀ z : VObj, memV z u ↔ ∃ y : VObj, memV y a ∧ memV z y := by
  induction ha with
  | zNat n =>
    cases n with
    | zero =>
      refine ⟨zNatV 0, InBZ.zNat 0, fun z => ?_⟩
      constructor
      · intro h; rcases (memV_zNat_iff z 0).mp h with ⟨m, hm, _⟩; exact absurd hm (Nat.succ_ne_zero m)
      · rintro ⟨y, hy, _⟩; rcases (memV_zNat_iff y 0).mp hy with ⟨m, hm, _⟩; exact absurd hm (Nat.succ_ne_zero m)
    | succ k =>
      refine ⟨zNatV k, InBZ.zNat k, fun z => ?_⟩
      constructor
      · intro h; exact ⟨zNatV k, (memV_zNat_iff _ _).mpr ⟨k, rfl, rfl⟩, h⟩
      · rintro ⟨y, hy, hzy⟩
        rcases (memV_zNat_iff y (k + 1)).mp hy with ⟨m, hm, rfl⟩
        have : m = k := Nat.succ.inj hm
        subst this; exact hzy
  | cofinOmega N =>
    refine ⟨cofinOmegaV (N - 1), InBZ.cofinOmega (N - 1), fun z => ?_⟩
    rw [memV_cofinOmega_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨zNatV (n + 1), (memV_cofinOmega_iff _ N).mpr ⟨n + 1, by omega, rfl⟩,
        (memV_zNat_iff _ _).mpr ⟨n, rfl, rfl⟩⟩
    · rintro ⟨y, hy, hzy⟩
      rcases (memV_cofinOmega_iff y N).mp hy with ⟨m, hm, rfl⟩
      rcases (memV_zNat_iff z m).mp hzy with ⟨n, hn, rfl⟩
      exact ⟨n, by omega, rfl⟩
  | cofinW k N =>
    let M := max (2 * k + 1) N
    rcases zModel_single (zNatV (2 * k)) with ⟨s, hs⟩
    rcases zModel_unionBin s (cofinOmegaV M) with ⟨u, hu⟩
    refine ⟨u, InBZ.union (InBZ.single (InBZ.zNat (2 * k)) hs) (InBZ.cofinOmega M) hu, fun z => ?_⟩
    rw [hu z, hs z, memV_cofinOmega_iff]
    constructor
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨pairNatV k M, (memV_cofinWV_iff _ k N).mpr ⟨M, by omega, by omega, rfl⟩,
          (memV_pairNatV_iff _ k M).mpr (Or.inl rfl)⟩
      · exact ⟨pairNatV k m, (memV_cofinWV_iff _ k N).mpr ⟨m, by omega, by omega, rfl⟩,
          (memV_pairNatV_iff _ k m).mpr (Or.inr rfl)⟩
    · rintro ⟨y, hy, hzy⟩
      rcases (memV_cofinWV_iff y k N).mp hy with ⟨m, hlt, hge, rfl⟩
      rcases (memV_pairNatV_iff z k m).mp hzy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨m, by omega, rfl⟩
  | @single a s ha hs _ =>
    refine ⟨a, ha, fun z => ?_⟩
    exact ⟨fun hza => ⟨a, (hs a).mpr rfl, hza⟩,
           fun ⟨y, hys, hzy⟩ => (hs y).mp hys ▸ hzy⟩
  | @union a b u _ _ hu iha ihb =>
    rcases iha with ⟨ua, huaIn, hua⟩
    rcases ihb with ⟨ub, hubIn, hub⟩
    rcases zModel_unionBin ua ub with ⟨uab, huab⟩
    refine ⟨uab, InBZ.union huaIn hubIn huab, fun z => ?_⟩
    rw [huab z, hua z, hub z]
    constructor
    · rintro (⟨y, hya, hzy⟩ | ⟨y, hyb, hzy⟩)
      · exact ⟨y, (hu y).mpr (Or.inl hya), hzy⟩
      · exact ⟨y, (hu y).mpr (Or.inr hyb), hzy⟩
    · rintro ⟨y, hyu, hzy⟩
      rcases (hu y).mp hyu with hya | hyb
      · exact Or.inl ⟨y, hya, hzy⟩
      · exact Or.inr ⟨y, hyb, hzy⟩

private lemma bzModel_union : SatisfiesUnion BZModel := by
  intro a
  rcases inBZ_bigUnion a.property with ⟨u, huIn, hu⟩
  refine ⟨⟨u, huIn⟩, fun z => ?_⟩
  change memV z.val u ↔ ∃ y : BZModel.Dom, memV y.val a.val ∧ memV z.val y.val
  rw [hu z.val]
  exact ⟨fun ⟨y, hya, hzy⟩ => ⟨⟨y, inBZ_transitive a.property hya⟩, hya, hzy⟩,
         fun ⟨y, hya, hzy⟩ => ⟨y.val, hya, hzy⟩⟩

private lemma omegaV_eq_cofin0 : omegaV = cofinOmegaV 0 :=
  zModel_ext omegaV (cofinOmegaV 0) (fun (z : VObj) => by
    change memV z omegaV ↔ memV z (cofinOmegaV 0)
    rw [memV_omega_iff, memV_cofinOmega_iff]
    exact ⟨fun ⟨n, h⟩ => ⟨n, Nat.zero_le n, h⟩, fun ⟨n, _, h⟩ => ⟨n, h⟩⟩)

private lemma omegaV_inBZ : InBZ omegaV := by
  rw [omegaV_eq_cofin0]; exact InBZ.cofinOmega 0

private def omegaBZ : BZModel.Dom := ⟨omegaV, omegaV_inBZ⟩

private lemma bzModel_infinity : SatisfiesInfinity BZModel := by
  refine ⟨omegaBZ, ⟨⟨zNatV 0, InBZ.zNat 0⟩, (memV_omega_iff _).mpr ⟨0, rfl⟩, fun z hz => ?_⟩, ?_⟩
  · rcases (memV_zNat_iff z.val 0).mp hz with ⟨m, hm, _⟩
    exact Nat.succ_ne_zero m hm
  · intro x hx
    rcases (memV_omega_iff x.val).mp hx with ⟨n, hn⟩
    refine ⟨⟨zNatV (n + 1), InBZ.zNat (n + 1)⟩, (memV_omega_iff _).mpr ⟨n + 1, rfl⟩, fun z => ?_⟩
    change memV z.val (zNatV (n + 1)) ↔ z = x
    rw [memV_zNat_iff]
    constructor
    · rintro ⟨m, hm, hzm⟩
      have : m = n := Nat.succ.inj hm
      subst this
      exact Subtype.ext (hzm.trans hn.symm)
    · rintro rfl
      exact ⟨n, rfl, hn⟩

/-! ## Section 5: Bounded Ehrenfeucht–Fraïssé Games and `Δ₀`-Separation in `BZModel` -/

private lemma pairNatV_ne_zNatV (k m n : Nat) (hlt : 2 * k < m) : pairNatV k m ≠ zNatV n := by
  intro heq
  have h1 : memV (zNatV (2 * k)) (zNatV n) := heq ▸ (memV_pairNatV_iff _ k m).mpr (Or.inl rfl)
  have h2 : memV (zNatV m) (zNatV n) := heq ▸ (memV_pairNatV_iff _ k m).mpr (Or.inr rfl)
  rcases (memV_zNat_iff _ n).mp h1 with ⟨a, ha, hae⟩
  rcases (memV_zNat_iff _ n).mp h2 with ⟨b, hb, hbe⟩
  have := (zNatV_injective hae).symm
  have := (zNatV_injective hbe).symm
  omega

private lemma pairNatV_eq_iff {k₁ m₁ k₂ m₂ : Nat} (h1 : 2 * k₁ < m₁) (h2 : 2 * k₂ < m₂) :
    pairNatV k₁ m₁ = pairNatV k₂ m₂ ↔ k₁ = k₂ ∧ m₁ = m₂ := by
  constructor
  · intro heq
    have hm1 : memV (zNatV (2 * k₁)) (pairNatV k₂ m₂) := heq ▸ (memV_pairNatV_iff _ k₁ m₁).mpr (Or.inl rfl)
    have hm2 : memV (zNatV m₁) (pairNatV k₂ m₂) := heq ▸ (memV_pairNatV_iff _ k₁ m₁).mpr (Or.inr rfl)
    rcases (memV_pairNatV_iff _ k₂ m₂).mp hm1 with e1 | e1 <;>
    rcases (memV_pairNatV_iff _ k₂ m₂).mp hm2 with e2 | e2
    · have := zNatV_injective e1; have := zNatV_injective e2; omega
    · have := zNatV_injective e1; have := zNatV_injective e2; exact ⟨by omega, by omega⟩
    · have := zNatV_injective e1; have := zNatV_injective e2; omega
    · have := zNatV_injective e1; have := zNatV_injective e2; omega
  · rintro ⟨rfl, rfl⟩; rfl

private def qDepth : SetForm → Nat
  | .eq _ _ => 0
  | .mem _ _ => 0
  | .bot => 0
  | .imp φ ψ => max (qDepth φ) (qDepth ψ)
  | .and φ ψ => max (qDepth φ) (qDepth ψ)
  | .or φ ψ => max (qDepth φ) (qDepth ψ)
  | .all φ => qDepth φ + 1
  | .ex φ => qDepth φ + 1
  | .ball _ φ => qDepth φ + 1
  | .bex _ φ => qDepth φ + 1

private def maxFreeVar : SetForm → Nat
  | .eq i j => max i j + 1
  | .mem i j => max i j + 1
  | .bot => 0
  | .imp φ ψ => max (maxFreeVar φ) (maxFreeVar ψ)
  | .and φ ψ => max (maxFreeVar φ) (maxFreeVar ψ)
  | .or φ ψ => max (maxFreeVar φ) (maxFreeVar ψ)
  | .all φ => maxFreeVar φ - 1
  | .ex φ => maxFreeVar φ - 1
  | .ball i φ => max (i + 1) (maxFreeVar φ - 1)
  | .bex i φ => max (i + 1) (maxFreeVar φ - 1)

private def EF : Nat → Nat → (Nat → VObj) → (Nat → VObj) → Prop
  | 0, r, ρ₁, ρ₂ =>
      ∀ i j : Nat, i < r → j < r →
        (ρ₁ i = ρ₁ j ↔ ρ₂ i = ρ₂ j) ∧ (memV (ρ₁ i) (ρ₁ j) ↔ memV (ρ₂ i) (ρ₂ j))
  | d + 1, r, ρ₁, ρ₂ =>
      EF 0 r ρ₁ ρ₂ ∧
      ∀ i : Nat, i < r →
        (∀ x : VObj, memV x (ρ₁ i) → ∃ y : VObj, memV y (ρ₂ i) ∧ EF d (r + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ y)) ∧
        (∀ y : VObj, memV y (ρ₂ i) → ∃ x : VObj, memV x (ρ₁ i) ∧ EF d (r + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ y))

private lemma ef_mono_depth :
    ∀ {d₁ d₂ r : Nat} {ρ₁ ρ₂ : Nat → VObj}, d₁ ≤ d₂ → EF d₂ r ρ₁ ρ₂ → EF d₁ r ρ₁ ρ₂
  | 0, 0, _, _, _, _, h => h
  | 0, _ + 1, _, _, _, _, h => by simp only [EF] at h ⊢; exact h.1
  | d₁ + 1, 0, _, _, _, hle, _ => absurd hle (Nat.not_succ_le_zero d₁)
  | d₁ + 1, d₂ + 1, _, _, _, hle, h => by
      simp only [EF] at h ⊢
      exact ⟨h.1, fun i hi =>
        ⟨fun x hx => let ⟨y, hy, hef⟩ := (h.2 i hi).1 x hx; ⟨y, hy, ef_mono_depth (Nat.le_of_succ_le_succ hle) hef⟩,
         fun y hy => let ⟨x, hx, hef⟩ := (h.2 i hi).2 y hy; ⟨x, hx, ef_mono_depth (Nat.le_of_succ_le_succ hle) hef⟩⟩⟩

private lemma ef_sat_delta0 (φ : SetForm) (hD0 : IsDelta0 φ) :
    ∀ (r : Nat) (ρ₁ ρ₂ : Nat → BZModel.Dom),
      maxFreeVar φ ≤ r →
      EF (qDepth φ) r (fun i => (ρ₁ i).val) (fun i => (ρ₂ i).val) →
      (Sat BZModel ρ₁ φ ↔ Sat BZModel ρ₂ φ) := by
  induction φ with
  | eq i j =>
    intro r ρ₁ ρ₂ hmv hef
    simp only [maxFreeVar] at hmv
    simp only [qDepth, EF] at hef
    have h0 := (hef i j (by omega) (by omega)).1
    simp only [Sat]
    exact ⟨fun h => Subtype.ext (h0.mp (congrArg Subtype.val h)),
           fun h => Subtype.ext (h0.mpr (congrArg Subtype.val h))⟩
  | mem i j =>
    intro r ρ₁ ρ₂ hmv hef
    simp only [maxFreeVar] at hmv
    simp only [qDepth, EF] at hef
    exact (hef i j (by omega) (by omega)).2
  | bot => intro _ _ _ _ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro r ρ₁ ρ₂ hmv hef
    simp only [maxFreeVar, qDepth] at hmv hef
    have h1 := ihφ hD0.1 r ρ₁ ρ₂ (Nat.le_trans (Nat.le_max_left _ _) hmv)
      (ef_mono_depth (Nat.le_max_left _ _) hef)
    have h2 := ihψ hD0.2 r ρ₁ ρ₂ (Nat.le_trans (Nat.le_max_right _ _) hmv)
      (ef_mono_depth (Nat.le_max_right _ _) hef)
    simp only [Sat]; rw [h1, h2]
  | and φ ψ ihφ ihψ =>
    intro r ρ₁ ρ₂ hmv hef
    simp only [maxFreeVar, qDepth] at hmv hef
    have h1 := ihφ hD0.1 r ρ₁ ρ₂ (Nat.le_trans (Nat.le_max_left _ _) hmv)
      (ef_mono_depth (Nat.le_max_left _ _) hef)
    have h2 := ihψ hD0.2 r ρ₁ ρ₂ (Nat.le_trans (Nat.le_max_right _ _) hmv)
      (ef_mono_depth (Nat.le_max_right _ _) hef)
    simp only [Sat]; rw [h1, h2]
  | or φ ψ ihφ ihψ =>
    intro r ρ₁ ρ₂ hmv hef
    simp only [maxFreeVar, qDepth] at hmv hef
    have h1 := ihφ hD0.1 r ρ₁ ρ₂ (Nat.le_trans (Nat.le_max_left _ _) hmv)
      (ef_mono_depth (Nat.le_max_left _ _) hef)
    have h2 := ihψ hD0.2 r ρ₁ ρ₂ (Nat.le_trans (Nat.le_max_right _ _) hmv)
      (ef_mono_depth (Nat.le_max_right _ _) hef)
    simp only [Sat]; rw [h1, h2]
  | all _ => exact False.elim hD0
  | ex _ => exact False.elim hD0
  | ball i φ ih =>
    intro r ρ₁ ρ₂ hmv hef
    simp only [maxFreeVar, qDepth, EF] at hmv hef
    have hi : i < r := by omega
    have hmv' : maxFreeVar φ ≤ r + 1 := by omega
    simp only [Sat]
    constructor
    · intro h a ha
      rcases (hef.2 i hi).2 a.val ha with ⟨x, hx, hef'⟩
      have hxt : InBZ x := inBZ_transitive (ρ₁ i).property hx
      have heq1 : (fun j => (extendEnv ρ₁ ⟨x, hxt⟩ j).val) = extendEnv (fun j => (ρ₁ j).val) x := by
        funext j; cases j <;> rfl
      have heq2 : (fun j => (extendEnv ρ₂ a j).val) = extendEnv (fun j => (ρ₂ j).val) a.val := by
        funext j; cases j <;> rfl
      rw [← heq1, ← heq2] at hef'
      exact (ih hD0 (r + 1) _ _ hmv' hef').mp (h ⟨x, hxt⟩ hx)
    · intro h a ha
      rcases (hef.2 i hi).1 a.val ha with ⟨y, hy, hef'⟩
      have hyt : InBZ y := inBZ_transitive (ρ₂ i).property hy
      have heq1 : (fun j => (extendEnv ρ₁ a j).val) = extendEnv (fun j => (ρ₁ j).val) a.val := by
        funext j; cases j <;> rfl
      have heq2 : (fun j => (extendEnv ρ₂ ⟨y, hyt⟩ j).val) = extendEnv (fun j => (ρ₂ j).val) y := by
        funext j; cases j <;> rfl
      rw [← heq1, ← heq2] at hef'
      exact (ih hD0 (r + 1) _ _ hmv' hef').mpr (h ⟨y, hyt⟩ hy)
  | bex i φ ih =>
    intro r ρ₁ ρ₂ hmv hef
    simp only [maxFreeVar, qDepth, EF] at hmv hef
    have hi : i < r := by omega
    have hmv' : maxFreeVar φ ≤ r + 1 := by omega
    simp only [Sat]
    constructor
    · rintro ⟨a, ha, hsat⟩
      rcases (hef.2 i hi).1 a.val ha with ⟨y, hy, hef'⟩
      have hyt : InBZ y := inBZ_transitive (ρ₂ i).property hy
      have heq1 : (fun j => (extendEnv ρ₁ a j).val) = extendEnv (fun j => (ρ₁ j).val) a.val := by
        funext j; cases j <;> rfl
      have heq2 : (fun j => (extendEnv ρ₂ ⟨y, hyt⟩ j).val) = extendEnv (fun j => (ρ₂ j).val) y := by
        funext j; cases j <;> rfl
      rw [← heq1, ← heq2] at hef'
      exact ⟨⟨y, hyt⟩, hy, (ih hD0 (r + 1) _ _ hmv' hef').mp hsat⟩
    · rintro ⟨a, ha, hsat⟩
      rcases (hef.2 i hi).2 a.val ha with ⟨x, hx, hef'⟩
      have hxt : InBZ x := inBZ_transitive (ρ₁ i).property hx
      have heq1 : (fun j => (extendEnv ρ₁ ⟨x, hxt⟩ j).val) = extendEnv (fun j => (ρ₁ j).val) x := by
        funext j; cases j <;> rfl
      have heq2 : (fun j => (extendEnv ρ₂ a j).val) = extendEnv (fun j => (ρ₂ j).val) a.val := by
        funext j; cases j <;> rfl
      rw [← heq1, ← heq2] at hef'
      exact ⟨⟨x, hxt⟩, hx, (ih hD0 (r + 1) _ _ hmv' hef').mpr hsat⟩

private inductive Support : Nat → VObj → Prop where
  | zNat {B n : Nat} : n ≤ B → Support B (zNatV n)
  | cofinOmega {B N : Nat} : N ≤ B → Support B (cofinOmegaV N)
  | cofinW {B k N : Nat} : 2 * k ≤ B → N ≤ B → Support B (cofinWV k N)
  | single {B : Nat} {a s : VObj} : Support B a → (∀ z, memV z s ↔ z = a) → Support (B + 1) s
  | union {B : Nat} {a b u : VObj} : Support B a → Support B b → (∀ z, memV z u ↔ memV z a ∨ memV z b) → Support B u

private lemma support_mono {B₁ B₂ : Nat} (h : B₁ ≤ B₂) {v : VObj} (hv : Support B₁ v) : Support B₂ v := by
  induction hv generalizing B₂ with
  | zNat hn => exact Support.zNat (Nat.le_trans hn h)
  | cofinOmega hN => exact Support.cofinOmega (Nat.le_trans hN h)
  | cofinW hk hN => exact Support.cofinW (Nat.le_trans hk h) (Nat.le_trans hN h)
  | @single B a s _ hs ih =>
    cases B₂ with
    | zero => exact absurd h (Nat.not_succ_le_zero B)
    | succ B₂' => exact Support.single (ih (Nat.le_of_succ_le_succ h)) hs
  | union _ _ hu iha ihb => exact Support.union (iha h) (ihb h) hu

private lemma exists_support {v : VObj} (hv : InBZ v) : ∃ B : Nat, Support B v := by
  induction hv with
  | zNat n => exact ⟨n, Support.zNat (Nat.le_refl n)⟩
  | cofinOmega N => exact ⟨N, Support.cofinOmega (Nat.le_refl N)⟩
  | cofinW k N => exact ⟨max (2 * k) N, Support.cofinW (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩
  | single _ hs ih =>
    rcases ih with ⟨B, hB⟩
    exact ⟨B + 1, Support.single hB hs⟩
  | union _ _ hu iha ihb =>
    rcases iha with ⟨B₁, hB₁⟩
    rcases ihb with ⟨B₂, hB₂⟩
    exact ⟨max B₁ B₂, Support.union (support_mono (Nat.le_max_left _ _) hB₁)
      (support_mono (Nat.le_max_right _ _) hB₂) hu⟩

private lemma support_pairNatV {B k m : Nat} (hk : 2 * k ≤ B) (hm : m ≤ B) :
    Support (B + 1) (pairNatV k m) := by
  rcases zModel_single (zNatV (2 * k)) with ⟨s₁, hs₁⟩
  rcases zModel_single (zNatV m) with ⟨s₂, hs₂⟩
  exact Support.union (Support.single (Support.zNat hk) hs₁) (Support.single (Support.zNat hm) hs₂)
    (fun z => by rw [memV_pairNatV_iff, hs₁, hs₂])

private lemma support_ne_zNat {B : Nat} {v : VObj} (hv : Support B v) :
    ∀ n : Nat, B < n → v ≠ zNatV n := by
  induction hv with
  | @zNat B m hm =>
    intro n hlt heq
    have := zNatV_injective heq; omega
  | @cofinOmega B N _ =>
    intro n _ heq
    have h1 : memV (zNatV N) (zNatV n) := heq ▸ (memV_cofinOmega_iff _ N).mpr ⟨N, Nat.le_refl N, rfl⟩
    have h2 : memV (zNatV (N + 1)) (zNatV n) := heq ▸ (memV_cofinOmega_iff _ N).mpr ⟨N + 1, Nat.le_succ N, rfl⟩
    rcases (memV_zNat_iff _ n).mp h1 with ⟨a, ha, hae⟩
    rcases (memV_zNat_iff _ n).mp h2 with ⟨b, hb, hbe⟩
    have := (zNatV_injective hae).symm; have := (zNatV_injective hbe).symm; omega
  | @cofinW B k N _ _ =>
    intro n _ heq
    let M := max (2 * k + 1) N
    have h1 : memV (pairNatV k M) (zNatV n) := heq ▸ (memV_cofinWV_iff _ k N).mpr ⟨M, by omega, by omega, rfl⟩
    rcases (memV_zNat_iff _ n).mp h1 with ⟨a, _, hae⟩
    exact pairNatV_ne_zNatV k M a (by omega) hae
  | @single B a s _ hs ih =>
    intro n hlt heq
    have ha : memV a (zNatV n) := heq ▸ (hs a).mpr rfl
    rcases (memV_zNat_iff a n).mp ha with ⟨m, hm, hmeq⟩
    exact ih m (by omega) hmeq
  | @union B a b u _ _ hu iha ihb =>
    intro n hlt heq
    cases n with
    | zero => omega
    | succ m =>
      have hmem : memV (zNatV m) u := heq.symm ▸ (memV_zNat_iff _ (m + 1)).mpr ⟨m, rfl, rfl⟩
      rcases (hu (zNatV m)).mp hmem with hma | hmb
      · have haeq : a = zNatV (m + 1) := zModel_ext a (zNatV (m + 1)) (fun z => by
          constructor
          · intro hza; exact heq ▸ (hu z).mpr (Or.inl hza)
          · intro hz
            rcases (memV_zNat_iff z (m + 1)).mp hz with ⟨r, hr, rfl⟩
            have : r = m := Nat.succ.inj hr; subst this; exact hma)
        exact iha (m + 1) hlt haeq
      · have hbeq : b = zNatV (m + 1) := zModel_ext b (zNatV (m + 1)) (fun z => by
          constructor
          · intro hzb; exact heq ▸ (hu z).mpr (Or.inr hzb)
          · intro hz
            rcases (memV_zNat_iff z (m + 1)).mp hz with ⟨r, hr, rfl⟩
            have : r = m := Nat.succ.inj hr; subst this; exact hmb)
        exact ihb (m + 1) hlt hbeq

private lemma support_ne_pairNat {B : Nat} {v : VObj} (hv : Support B v) :
    ∀ k m : Nat, 2 * k < m → B < m → v ≠ pairNatV k m := by
  induction hv with
  | @zNat B n _ =>
    intro k m hlt _ heq
    exact pairNatV_ne_zNatV k m n hlt heq.symm
  | @cofinOmega B N _ =>
    intro k m _ _ heq
    have h0 : memV (zNatV N) (pairNatV k m) := heq ▸ (memV_cofinOmega_iff _ N).mpr ⟨N, Nat.le_refl N, rfl⟩
    have h1 : memV (zNatV (N + 1)) (pairNatV k m) := heq ▸ (memV_cofinOmega_iff _ N).mpr ⟨N + 1, by omega, rfl⟩
    have h2 : memV (zNatV (N + 2)) (pairNatV k m) := heq ▸ (memV_cofinOmega_iff _ N).mpr ⟨N + 2, by omega, rfl⟩
    rcases (memV_pairNatV_iff _ k m).mp h0 with e0 | e0 <;>
    rcases (memV_pairNatV_iff _ k m).mp h1 with e1 | e1 <;>
    rcases (memV_pairNatV_iff _ k m).mp h2 with e2 | e2 <;>
    (have := zNatV_injective e0; have := zNatV_injective e1; have := zNatV_injective e2; omega)
  | @cofinW B k' N _ _ =>
    intro k m _ _ heq
    let M := max (2 * k' + 1) N
    have h1 : memV (pairNatV k' M) (pairNatV k m) := heq ▸ (memV_cofinWV_iff _ k' N).mpr ⟨M, by omega, by omega, rfl⟩
    rcases (memV_pairNatV_iff _ k m).mp h1 with e | e
    · exact pairNatV_ne_zNatV k' M (2 * k) (by omega) e
    · exact pairNatV_ne_zNatV k' M m (by omega) e
  | @single B a s _ hs _ =>
    intro k m hlt _ heq
    have h1 : zNatV (2 * k) = a := (hs _).mp (heq.symm ▸ (memV_pairNatV_iff _ k m).mpr (Or.inl rfl))
    have h2 : zNatV m = a := (hs _).mp (heq.symm ▸ (memV_pairNatV_iff _ k m).mpr (Or.inr rfl))
    have := zNatV_injective (h1.trans h2.symm); omega
  | @union B a b u ha hb hu iha ihb =>
    intro k m hlt hBm heq
    have hm : memV (zNatV m) u := heq.symm ▸ (memV_pairNatV_iff _ k m).mpr (Or.inr rfl)
    rcases (hu (zNatV m)).mp hm with hma | hmb
    · by_cases hka : memV (zNatV (2 * k)) a
      · have haeq : a = pairNatV k m := zModel_ext a (pairNatV k m) (fun z => by
          constructor
          · intro hza; exact heq ▸ (hu z).mpr (Or.inl hza)
          · intro hz; rcases (memV_pairNatV_iff z k m).mp hz with rfl | rfl <;> assumption)
        exact iha k m hlt hBm haeq
      · have haeq : a = zNatV (m + 1) := zModel_ext a (zNatV (m + 1)) (fun z => by
          constructor
          · intro hza
            have hzu : memV z (pairNatV k m) := heq ▸ (hu z).mpr (Or.inl hza)
            rcases (memV_pairNatV_iff z k m).mp hzu with rfl | rfl
            · exact absurd hza hka
            · exact (memV_zNat_iff _ (m + 1)).mpr ⟨m, rfl, rfl⟩
          · intro hz
            rcases (memV_zNat_iff z (m + 1)).mp hz with ⟨r, hr, rfl⟩
            have : r = m := Nat.succ.inj hr; subst this; exact hma)
        exact support_ne_zNat ha (m + 1) (by omega) haeq
    · by_cases hkb : memV (zNatV (2 * k)) b
      · have hbeq : b = pairNatV k m := zModel_ext b (pairNatV k m) (fun z => by
          constructor
          · intro hzb; exact heq ▸ (hu z).mpr (Or.inr hzb)
          · intro hz; rcases (memV_pairNatV_iff z k m).mp hz with rfl | rfl <;> assumption)
        exact ihb k m hlt hBm hbeq
      · have hbeq : b = zNatV (m + 1) := zModel_ext b (zNatV (m + 1)) (fun z => by
          constructor
          · intro hzb
            have hzu : memV z (pairNatV k m) := heq ▸ (hu z).mpr (Or.inr hzb)
            rcases (memV_pairNatV_iff z k m).mp hzu with rfl | rfl
            · exact absurd hzb hkb
            · exact (memV_zNat_iff _ (m + 1)).mpr ⟨m, rfl, rfl⟩
          · intro hz
            rcases (memV_zNat_iff z (m + 1)).mp hz with ⟨r, hr, rfl⟩
            have : r = m := Nat.succ.inj hr; subst this; exact hmb)
        exact support_ne_zNat hb (m + 1) (by omega) hbeq

private lemma support_zNat_mem_const {B : Nat} {v : VObj} (hv : Support B v)
    {n₁ n₂ : Nat} (h1 : B < n₁) (h2 : B < n₂) :
    memV (zNatV n₁) v ↔ memV (zNatV n₂) v := by
  induction hv with
  | @zNat B k hk =>
    rw [memV_zNat_iff, memV_zNat_iff]
    constructor <;> (rintro ⟨m, hm, hmeq⟩; have := zNatV_injective hmeq; omega)
  | @cofinOmega B N hN =>
    rw [memV_cofinOmega_iff, memV_cofinOmega_iff]
    exact ⟨fun _ => ⟨n₂, by omega, rfl⟩, fun _ => ⟨n₁, by omega, rfl⟩⟩
  | @cofinW B k N _ _ =>
    rw [memV_cofinWV_iff, memV_cofinWV_iff]
    constructor <;> (rintro ⟨m, hlt, _, heq⟩; exact absurd heq.symm (pairNatV_ne_zNatV k m _ hlt))
  | @single B a s ha hs _ =>
    rw [hs, hs]
    exact ⟨fun h => absurd h.symm (support_ne_zNat ha n₁ (by omega)),
           fun h => absurd h.symm (support_ne_zNat ha n₂ (by omega))⟩
  | union _ _ hu iha ihb =>
    rw [hu, hu, iha h1 h2, ihb h1 h2]

private lemma support_pairNat_mem_const {B : Nat} {v : VObj} (hv : Support B v)
    {k m₁ m₂ : Nat} (hk1 : 2 * k < m₁) (hk2 : 2 * k < m₂) (h1 : B < m₁) (h2 : B < m₂) :
    memV (pairNatV k m₁) v ↔ memV (pairNatV k m₂) v := by
  induction hv with
  | @zNat B n _ =>
    rw [memV_zNat_iff, memV_zNat_iff]
    constructor <;> (rintro ⟨r, _, heq⟩; exact absurd heq (pairNatV_ne_zNatV k _ r (by omega)))
  | @cofinOmega B N _ =>
    rw [memV_cofinOmega_iff, memV_cofinOmega_iff]
    constructor <;> (rintro ⟨r, _, heq⟩; exact absurd heq (pairNatV_ne_zNatV k _ r (by omega)))
  | @cofinW B k' N hk' hN =>
    rw [memV_cofinWV_iff, memV_cofinWV_iff]
    constructor
    · rintro ⟨m, hlt, _, heq⟩
      rcases (pairNatV_eq_iff hk1 hlt).mp heq with ⟨rfl, rfl⟩
      exact ⟨m₂, hk2, by omega, rfl⟩
    · rintro ⟨m, hlt, _, heq⟩
      rcases (pairNatV_eq_iff hk2 hlt).mp heq with ⟨rfl, rfl⟩
      exact ⟨m₁, hk1, by omega, rfl⟩
  | @single B a s ha hs _ =>
    rw [hs, hs]
    exact ⟨fun h => absurd h.symm (support_ne_pairNat ha k m₁ hk1 (by omega)),
           fun h => absurd h.symm (support_ne_pairNat ha k m₂ hk2 (by omega))⟩
  | union _ _ hu iha ihb =>
    rw [hu, hu, iha h1 h2, ihb h1 h2]

private lemma support_mem_cases {B : Nat} {v : VObj} (hv : Support B v) {x : VObj} (hx : memV x v) :
    Support (B + 1) x
    ∨ (∃ n : Nat, B < n ∧ x = zNatV n ∧ ∀ n' : Nat, B < n' → memV (zNatV n') v)
    ∨ (∃ k m : Nat, 2 * k ≤ B ∧ B < m ∧ x = pairNatV k m ∧ ∀ m' : Nat, B < m' → memV (pairNatV k m') v) := by
  induction hv with
  | @zNat B k hk =>
    rcases (memV_zNat_iff x k).mp hx with ⟨m, hm, rfl⟩
    exact Or.inl (Support.zNat (by omega))
  | @cofinOmega B N hN =>
    rcases (memV_cofinOmega_iff x N).mp hx with ⟨n, hn, rfl⟩
    by_cases hle : n ≤ B
    · exact Or.inl (Support.zNat (by omega))
    · exact Or.inr (Or.inl ⟨n, by omega, rfl, fun n' hn' => (memV_cofinOmega_iff _ N).mpr ⟨n', by omega, rfl⟩⟩)
  | @cofinW B k N hk hN =>
    rcases (memV_cofinWV_iff x k N).mp hx with ⟨m, hlt, hge, rfl⟩
    by_cases hle : m ≤ B
    · exact Or.inl (support_pairNatV hk hle)
    · exact Or.inr (Or.inr ⟨k, m, hk, by omega, rfl,
        fun m' hm' => (memV_cofinWV_iff _ k N).mpr ⟨m', by omega, by omega, rfl⟩⟩)
  | @single B a s ha hs _ =>
    rw [(hs x).mp hx]
    exact Or.inl (support_mono (by omega) ha)
  | @union B a b u _ _ hu iha ihb =>
    rcases (hu x).mp hx with hxa | hxb
    · rcases iha hxa with hs | ⟨n, hn, rfl, hall⟩ | ⟨k, m, hk, hm, rfl, hall⟩
      · exact Or.inl hs
      · exact Or.inr (Or.inl ⟨n, hn, rfl, fun n' hn' => (hu _).mpr (Or.inl (hall n' hn'))⟩)
      · exact Or.inr (Or.inr ⟨k, m, hk, hm, rfl, fun m' hm' => (hu _).mpr (Or.inl (hall m' hm'))⟩)
    · rcases ihb hxb with hs | ⟨n, hn, rfl, hall⟩ | ⟨k, m, hk, hm, rfl, hall⟩
      · exact Or.inl hs
      · exact Or.inr (Or.inl ⟨n, hn, rfl, fun n' hn' => (hu _).mpr (Or.inr (hall n' hn'))⟩)
      · exact Or.inr (Or.inr ⟨k, m, hk, hm, rfl, fun m' hm' => (hu _).mpr (Or.inr (hall m' hm'))⟩)

private inductive Slot : Type where
  | pinned : VObj → Slot
  | nat : Nat → Nat → Slot
  | pair : Nat → Nat → Nat → Slot

private def Slot.left : Slot → VObj
  | .pinned v => v
  | .nat n _ => zNatV n
  | .pair k n _ => pairNatV k n

private def Slot.right : Slot → VObj
  | .pinned v => v
  | .nat _ m => zNatV m
  | .pair k _ m => pairNatV k m

private def pow3 : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * pow3 n

private def pow4 : Nat → Nat
  | 0 => 1
  | n + 1 => 4 * pow4 n

private lemma pow3_pos (d : Nat) : 1 ≤ pow3 d := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ d ih => simp only [pow3]; omega

private lemma pow3_le_pow4 (d : Nat) : pow3 d ≤ pow4 d := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ d ih => simp only [pow3, pow4]; omega

private def Slot.ok (d L : Nat) : Slot → Prop
  | .pinned v => Support L v
  | .nat n m => L + pow4 (d + 1) < n ∧ L + pow4 (d + 1) < m
  | .pair k n m => 2 * k ≤ L ∧ L + pow4 (d + 1) < n ∧ L + pow4 (d + 1) < m

private def Slot.largeL : Slot → Option Nat
  | .pinned _ => none
  | .nat n _ => some n
  | .pair _ n _ => some n

private def Slot.largeR : Slot → Option Nat
  | .pinned _ => none
  | .nat _ m => some m
  | .pair _ _ m => some m

private def distMatch (D n₁ m₁ n₂ m₂ : Nat) : Prop :=
  ∀ δ : Nat, δ ≤ D → (n₁ + δ = n₂ ↔ m₁ + δ = m₂) ∧ (n₂ + δ = n₁ ↔ m₂ + δ = m₁)

private def SlotCompat (D : Nat) (s₁ s₂ : Slot) : Prop :=
  ∀ n₁ m₁ n₂ m₂ : Nat,
    s₁.largeL = some n₁ → s₁.largeR = some m₁ →
    s₂.largeL = some n₂ → s₂.largeR = some m₂ →
    distMatch D n₁ m₁ n₂ m₂

private def Match (d L r : Nat) (s : Nat → Slot) : Prop :=
  (∀ i : Nat, i < r → (s i).ok d L) ∧
  (∀ i j : Nat, i < r → j < r → SlotCompat (pow3 d) (s i) (s j))

private lemma distMatch_symm {D n₁ m₁ n₂ m₂ : Nat} (h : distMatch D n₁ m₁ n₂ m₂) :
    distMatch D n₂ m₂ n₁ m₁ :=
  fun δ hδ => ⟨(h δ hδ).2, (h δ hδ).1⟩

private lemma distMatch_refl (D n m : Nat) : distMatch D n m n m :=
  fun _ _ => ⟨by omega, by omega⟩

private lemma slot_ef0 {d L r : Nat} {s : Nat → Slot} (hm : Match d L r s) :
    EF 0 r (fun i => (s i).left) (fun i => (s i).right) := by
  simp only [EF]
  intro i j hi hj
  have hok_i := hm.1 i hi
  have hok_j := hm.1 j hj
  have hcomp := hm.2 i j hi hj
  have h4pos : 2 ≤ pow4 (d + 1) := by
    have := pow3_le_pow4 d
    have := pow3_pos d
    simp only [pow4]; omega
  have h3pos : 1 ≤ pow3 d := pow3_pos d
  cases hsi : s i <;> cases hsj : s j <;> simp only [hsi, hsj] at hok_i hok_j hcomp <;>
    simp only [Slot.left, Slot.right, Slot.ok] at hok_i hok_j ⊢
  -- 1. pinned, pinned
  · exact ⟨trivial, trivial⟩
  -- 2. pinned, nat
  · constructor
    · exact ⟨fun h => absurd h (support_ne_zNat hok_i _ (by omega)),
             fun h => absurd h (support_ne_zNat hok_i _ (by omega))⟩
    · rw [memV_zNat_iff, memV_zNat_iff]
      exact ⟨fun ⟨a, ha, hae⟩ => absurd hae (support_ne_zNat hok_i a (by omega)),
             fun ⟨a, ha, hae⟩ => absurd hae (support_ne_zNat hok_i a (by omega))⟩
  -- 3. pinned, pair
  · constructor
    · exact ⟨fun h => absurd h (support_ne_pairNat hok_i _ _ (by omega) (by omega)),
             fun h => absurd h (support_ne_pairNat hok_i _ _ (by omega) (by omega))⟩
    · rw [memV_pairNatV_iff, memV_pairNatV_iff]
      exact ⟨fun h => h.elim Or.inl (fun e => absurd e (support_ne_zNat hok_i _ (by omega))),
             fun h => h.elim Or.inl (fun e => absurd e (support_ne_zNat hok_i _ (by omega)))⟩
  -- 4. nat, pinned
  · constructor
    · exact ⟨fun h => absurd h.symm (support_ne_zNat hok_j _ (by omega)),
             fun h => absurd h.symm (support_ne_zNat hok_j _ (by omega))⟩
    · exact support_zNat_mem_const hok_j (by omega) (by omega)
  -- 5. nat, nat
  · have hdm := hcomp _ _ _ _ rfl rfl rfl rfl
    have heq0 := (hdm 0 (Nat.zero_le _)).1
    have heq1 := (hdm 1 h3pos).1
    constructor
    · exact ⟨fun h => congrArg zNatV (by have := zNatV_injective h; omega),
             fun h => congrArg zNatV (by have := zNatV_injective h; omega)⟩
    · rw [memV_zNat_iff, memV_zNat_iff]
      constructor
      · rintro ⟨a, ha, hae⟩
        have := zNatV_injective hae
        exact ⟨_, by omega, rfl⟩
      · rintro ⟨a, ha, hae⟩
        have := zNatV_injective hae
        exact ⟨_, by omega, rfl⟩
  -- 6. nat, pair
  · have hdm := hcomp _ _ _ _ rfl rfl rfl rfl
    have heq0 := (hdm 0 (Nat.zero_le _)).1
    constructor
    · exact ⟨fun h => absurd h.symm (pairNatV_ne_zNatV _ _ _ (by omega)),
             fun h => absurd h.symm (pairNatV_ne_zNatV _ _ _ (by omega))⟩
    · rw [memV_pairNatV_iff, memV_pairNatV_iff]
      constructor
      · rintro (e | e)
        · have := zNatV_injective e; omega
        · have := zNatV_injective e; exact Or.inr (congrArg zNatV (by omega))
      · rintro (e | e)
        · have := zNatV_injective e; omega
        · have := zNatV_injective e; exact Or.inr (congrArg zNatV (by omega))
  -- 7. pair, pinned
  · constructor
    · exact ⟨fun h => absurd h.symm (support_ne_pairNat hok_j _ _ (by omega) (by omega)),
             fun h => absurd h.symm (support_ne_pairNat hok_j _ _ (by omega) (by omega))⟩
    · exact support_pairNat_mem_const hok_j (by omega) (by omega) (by omega) (by omega)
  -- 8. pair, nat
  · constructor
    · exact ⟨fun h => absurd h (pairNatV_ne_zNatV _ _ _ (by omega)),
             fun h => absurd h (pairNatV_ne_zNatV _ _ _ (by omega))⟩
    · rw [memV_zNat_iff, memV_zNat_iff]
      exact ⟨fun ⟨a, _, hae⟩ => absurd hae (pairNatV_ne_zNatV _ _ a (by omega)),
             fun ⟨a, _, hae⟩ => absurd hae (pairNatV_ne_zNatV _ _ a (by omega))⟩
  -- 9. pair, pair
  · have hdm := hcomp _ _ _ _ rfl rfl rfl rfl
    have heq0 := (hdm 0 (Nat.zero_le _)).1
    constructor
    · rw [pairNatV_eq_iff (by omega) (by omega), pairNatV_eq_iff (by omega) (by omega)]
      exact ⟨fun ⟨hk, hn⟩ => ⟨hk, by omega⟩, fun ⟨hk, hn⟩ => ⟨hk, by omega⟩⟩
    · rw [memV_pairNatV_iff, memV_pairNatV_iff]
      exact ⟨fun h => h.elim (fun e => absurd e (pairNatV_ne_zNatV _ _ _ (by omega)))
                             (fun e => absurd e (pairNatV_ne_zNatV _ _ _ (by omega))),
             fun h => h.elim (fun e => absurd e (pairNatV_ne_zNatV _ _ _ (by omega)))
                             (fun e => absurd e (pairNatV_ne_zNatV _ _ _ (by omega)))⟩

private lemma max_largeR (r : Nat) (s : Nat → Slot) :
    ∃ M : Nat, ∀ j : Nat, j < r → ∀ m : Nat, (s j).largeR = some m → m ≤ M := by
  induction r with
  | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ r ih =>
    rcases ih with ⟨M, hM⟩
    cases hs : s r with
    | pinned _ =>
      refine ⟨M, fun j hj m hm => ?_⟩
      by_cases hjr : j < r
      · exact hM j hjr m hm
      · have : j = r := by omega
        subst this; rw [hs] at hm; cases hm
    | nat _ mr =>
      refine ⟨max M mr, fun j hj m hm => ?_⟩
      by_cases hjr : j < r
      · exact Nat.le_trans (hM j hjr m hm) (Nat.le_max_left _ _)
      · have : j = r := by omega
        subst this; rw [hs] at hm; injection hm with h; subst h; exact Nat.le_max_right _ _
    | pair _ _ mr =>
      refine ⟨max M mr, fun j hj m hm => ?_⟩
      by_cases hjr : j < r
      · exact Nat.le_trans (hM j hjr m hm) (Nat.le_max_left _ _)
      · have : j = r := by omega
        subst this; rw [hs] at hm; injection hm with h; subst h; exact Nat.le_max_right _ _

private lemma choose_partner_nat (d L r : Nat) (s : Nat → Slot) (hm : Match (d + 1) L r s)
    (n : Nat) (_hn : L + pow4 (d + 1) < n) :
    ∃ m : Nat, L + pow4 (d + 1) < m ∧
      ∀ j : Nat, j < r → ∀ n' m' : Nat,
        (s j).largeL = some n' → (s j).largeR = some m' → distMatch (pow3 d) n m n' m' := by
  have h34 : pow3 d ≤ pow4 (d + 1) := by
    have := pow3_le_pow4 d
    simp only [pow4]; omega
  by_cases hnear : ∃ j : Nat, j < r ∧ ∃ nj mj : Nat,
      (s j).largeL = some nj ∧ (s j).largeR = some mj ∧
      (n ≤ nj + pow3 d ∧ nj ≤ n + pow3 d)
  · rcases hnear with ⟨j₀, hj₀, nj, mj, hL0, hR0, hle1, hle2⟩
    have hok0 := hm.1 j₀ hj₀
    have hmj_big : L + pow4 (d + 2) < mj := by
      cases hs0 : s j₀ <;> rw [hs0] at hok0 hR0
      · cases hR0
      · injection hR0 with h; subst h; exact hok0.2
      · injection hR0 with h; subst h; exact hok0.2.2
    let m : Nat := if n ≥ nj then mj + (n - nj) else mj - (nj - n)
    have hm_big : L + pow4 (d + 1) < m := by
      have h4step : pow4 (d + 2) = 4 * pow4 (d + 1) := rfl
      dsimp only [m]
      split <;> omega
    refine ⟨m, hm_big, fun j hj n' m' hLj hRj δ hδ => ?_⟩
    have hdm0 := hm.2 j₀ j hj₀ hj nj mj n' m' hL0 hR0 hLj hRj
    have h3step : pow3 (d + 1) = 3 * pow3 d := rfl
    have hmdiff : (n ≥ nj ∧ m = mj + (n - nj)) ∨ (n < nj ∧ m + (nj - n) = mj) := by
      dsimp only [m]
      by_cases hge : n ≥ nj
      · simp [hge]
      · simp only [hge, ↓reduceIte]
        right
        have : nj - n ≤ mj := by
          have h4step : pow4 (d + 2) = 4 * pow4 (d + 1) := rfl
          omega
        omega
    constructor
    · constructor
      · intro hnd
        rcases hmdiff with ⟨hge, hmdef⟩ | ⟨hlt, hmdef⟩
        · have hdist : nj + (n - nj + δ) = n' := by omega
          have hle : n - nj + δ ≤ pow3 (d + 1) := by omega
          have := (hdm0 (n - nj + δ) hle).1.mp hdist
          omega
        · by_cases hcmp : nj ≤ n'
          · have hdist : nj + (n' - nj) = n' := by omega
            have hle : n' - nj ≤ pow3 (d + 1) := by omega
            have := (hdm0 (n' - nj) hle).1.mp hdist
            omega
          · have hdist : n' + (nj - n') = nj := by omega
            have hle : nj - n' ≤ pow3 (d + 1) := by omega
            have := (hdm0 (nj - n') hle).2.mp hdist
            omega
      · intro hmd
        rcases hmdiff with ⟨hge, hmdef⟩ | ⟨hlt, hmdef⟩
        · have hdist : mj + (n - nj + δ) = m' := by omega
          have hle : n - nj + δ ≤ pow3 (d + 1) := by omega
          have := (hdm0 (n - nj + δ) hle).1.mpr hdist
          omega
        · by_cases hcmp : mj ≤ m'
          · have hdist : mj + (m' - mj) = m' := by omega
            have hle : m' - mj ≤ pow3 (d + 1) := by omega
            have := (hdm0 (m' - mj) hle).1.mpr hdist
            omega
          · have hdist : m' + (mj - m') = mj := by omega
            have hle : mj - m' ≤ pow3 (d + 1) := by omega
            have := (hdm0 (mj - m') hle).2.mpr hdist
            omega
    · constructor
      · intro hnd
        rcases hmdiff with ⟨hge, hmdef⟩ | ⟨hlt, hmdef⟩
        · by_cases hcmp : nj ≤ n'
          · have hdist : nj + (n' - nj) = n' := by omega
            have hle : n' - nj ≤ pow3 (d + 1) := by omega
            have := (hdm0 (n' - nj) hle).1.mp hdist
            omega
          · have hdist : n' + (nj - n') = nj := by omega
            have hle : nj - n' ≤ pow3 (d + 1) := by omega
            have := (hdm0 (nj - n') hle).2.mp hdist
            omega
        · have hdist : n' + (δ + (nj - n)) = nj := by omega
          have hle : δ + (nj - n) ≤ pow3 (d + 1) := by omega
          have := (hdm0 (δ + (nj - n)) hle).2.mp hdist
          omega
      · intro hmd
        rcases hmdiff with ⟨hge, hmdef⟩ | ⟨hlt, hmdef⟩
        · by_cases hcmp : mj ≤ m'
          · have hdist : mj + (m' - mj) = m' := by omega
            have hle : m' - mj ≤ pow3 (d + 1) := by omega
            have := (hdm0 (m' - mj) hle).1.mpr hdist
            omega
          · have hdist : m' + (mj - m') = mj := by omega
            have hle : mj - m' ≤ pow3 (d + 1) := by omega
            have := (hdm0 (mj - m') hle).2.mpr hdist
            omega
        · have hdist : m' + (δ + (nj - n)) = mj := by omega
          have hle : δ + (nj - n) ≤ pow3 (d + 1) := by omega
          have := (hdm0 (δ + (nj - n)) hle).2.mpr hdist
          omega
  · rcases max_largeR r s with ⟨M, hM⟩
    let m : Nat := max (L + pow4 (d + 1)) M + pow3 d + 1
    refine ⟨m, by omega, fun j hj n' m' hLj hRj δ hδ => ?_⟩
    have hm'le : m' ≤ M := hM j hj m' hRj
    have hfar : ¬ (n ≤ n' + pow3 d ∧ n' ≤ n + pow3 d) :=
      fun h => hnear ⟨j, hj, n', m', hLj, hRj, h⟩
    exact ⟨⟨fun h => absurd ⟨by omega, by omega⟩ hfar, fun h => by omega⟩,
           ⟨fun h => absurd ⟨by omega, by omega⟩ hfar, fun h => by omega⟩⟩

private def swapSlot : Slot → Slot
  | .pinned v => .pinned v
  | .nat n m => .nat m n
  | .pair k n m => .pair k m n

private lemma swapSlot_left (sl : Slot) : (swapSlot sl).left = sl.right := by
  cases sl <;> rfl

private lemma swapSlot_right (sl : Slot) : (swapSlot sl).right = sl.left := by
  cases sl <;> rfl

private lemma match_swap {d L r : Nat} {s : Nat → Slot} (hm : Match d L r s) :
    Match d L r (fun i => swapSlot (s i)) := by
  refine ⟨fun i hi => ?_, fun i j hi hj n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2 => ?_⟩
  · have h := hm.1 i hi
    cases hsi : s i <;> simp only [hsi, swapSlot, Slot.ok] at h ⊢
    · exact h
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.1, h.2.2, h.2.1⟩
  · have h1 : (s i).largeL = some m₁ ∧ (s i).largeR = some n₁ := by
      cases hsi : s i <;> simp only [hsi, swapSlot, Slot.largeL, Slot.largeR] at hL1 hR1 ⊢
      · cases hL1
      · exact ⟨hR1, hL1⟩
      · exact ⟨hR1, hL1⟩
    have h2 : (s j).largeL = some m₂ ∧ (s j).largeR = some n₂ := by
      cases hsj : s j <;> simp only [hsj, swapSlot, Slot.largeL, Slot.largeR] at hL2 hR2 ⊢
      · cases hL2
      · exact ⟨hR2, hL2⟩
      · exact ⟨hR2, hL2⟩
    have hdm := hm.2 i j hi hj m₁ n₁ m₂ n₂ h1.1 h1.2 h2.1 h2.2
    intro δ hδ
    exact ⟨(hdm δ hδ).1.symm, (hdm δ hδ).2.symm⟩

private lemma match_step_forth (d L r : Nat) (s : Nat → Slot) (hm : Match (d + 1) L r s)
    (i : Nat) (hi : i < r) (x : VObj) (hx : memV x (s i).left) :
    ∃ (L' : Nat) (sl : Slot), sl.left = x ∧ memV sl.right (s i).right ∧
      Match d L' (r + 1) (extendEnv s sl) := by
  have hok_i := hm.1 i hi
  have h4step : pow4 (d + 1 + 1) = 4 * pow4 (d + 1) := rfl
  have h3step : pow3 (d + 1) = 3 * pow3 d := rfl
  have h3pos : 1 ≤ pow3 d := pow3_pos d
  have h4pos : 4 ≤ pow4 (d + 1) := by
    have := pow3_le_pow4 d
    have := pow3_pos d
    simp only [pow4]; omega
  have hmono_ok : ∀ (L' : Nat), L ≤ L' → L' ≤ L + 2 * pow4 (d + 1) →
      ∀ j : Nat, j < r → (s j).ok d L' := by
    intro L' hLL' hL'b j hj
    have hok := hm.1 j hj
    cases hsj : s j <;> rw [hsj] at hok <;> simp only [Slot.ok] at hok ⊢
    · exact support_mono hLL' hok
    · exact ⟨by omega, by omega⟩
    · exact ⟨Nat.le_trans hok.1 hLL', by omega, by omega⟩
  have hmono_compat : ∀ j₁ j₂ : Nat, j₁ < r → j₂ < r → SlotCompat (pow3 d) (s j₁) (s j₂) := by
    intro j₁ j₂ h1 h2 n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2 δ hδ
    exact hm.2 j₁ j₂ h1 h2 n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2 δ (by omega)
  cases hsi : s i with
  | pinned v =>
    rw [hsi] at hok_i hx
    simp only [Slot.left, Slot.right, Slot.ok] at hok_i hx ⊢
    rcases support_mem_cases hok_i hx with hsup | ⟨n, hn, rfl, hall⟩ | ⟨k, n, hk, hn, rfl, hall⟩
    · refine ⟨L + 1, .pinned x, rfl, hx, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact hsup
        | succ j' => exact hmono_ok (L + 1) (Nat.le_succ L) (by omega) j' (by omega)
      · intro j₁ j₂ h1 h2 n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
        cases j₁ with
        | zero => cases hL1
        | succ j₁' =>
          cases j₂ with
          | zero => cases hL2
          | succ j₂' => exact hmono_compat j₁' j₂' (by omega) (by omega) n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
    · by_cases hsmall : n ≤ L + pow4 (d + 1)
      · let L' := L + pow4 (d + 1)
        refine ⟨L', .pinned (zNatV n), rfl, hx, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => exact Support.zNat hsmall
          | succ j' => exact hmono_ok L' (by omega) (by omega) j' (by omega)
        · intro j₁ j₂ h1 h2 n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
          cases j₁ with
          | zero => cases hL1
          | succ j₁' =>
            cases j₂ with
            | zero => cases hL2
            | succ j₂' => exact hmono_compat j₁' j₂' (by omega) (by omega) n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
      · rcases choose_partner_nat d L r s hm n (by omega) with ⟨m, hm_big, hcompat⟩
        refine ⟨L, .nat n m, rfl, hall m (by omega), ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => exact ⟨by omega, hm_big⟩
          | succ j' => exact hmono_ok L (Nat.le_refl L) (by omega) j' (by omega)
        · intro j₁ j₂ h1 h2 n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
          cases j₁ with
          | zero =>
            cases j₂ with
            | zero =>
              injection hL1 with e1; injection hR1 with e2; injection hL2 with e3; injection hR2 with e4
              subst e1; subst e2; subst e3; subst e4
              exact distMatch_refl _ _ _
            | succ j₂' =>
              injection hL1 with e1; injection hR1 with e2; subst e1; subst e2
              exact hcompat j₂' (by omega) n₂ m₂ hL2 hR2
          | succ j₁' =>
            cases j₂ with
            | zero =>
              injection hL2 with e1; injection hR2 with e2; subst e1; subst e2
              exact distMatch_symm (hcompat j₁' (by omega) n₁ m₁ hL1 hR1)
            | succ j₂' => exact hmono_compat j₁' j₂' (by omega) (by omega) n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
    · by_cases hsmall : n ≤ L + pow4 (d + 1)
      · let L' := L + pow4 (d + 1) + 1
        refine ⟨L', .pinned (pairNatV k n), rfl, hx, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => exact support_pairNatV (by omega) hsmall
          | succ j' => exact hmono_ok L' (by omega) (by omega) j' (by omega)
        · intro j₁ j₂ h1 h2 n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
          cases j₁ with
          | zero => cases hL1
          | succ j₁' =>
            cases j₂ with
            | zero => cases hL2
            | succ j₂' => exact hmono_compat j₁' j₂' (by omega) (by omega) n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
      · rcases choose_partner_nat d L r s hm n (by omega) with ⟨m, hm_big, hcompat⟩
        refine ⟨L, .pair k n m, rfl, hall m (by omega), ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => exact ⟨hk, by omega, hm_big⟩
          | succ j' => exact hmono_ok L (Nat.le_refl L) (by omega) j' (by omega)
        · intro j₁ j₂ h1 h2 n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
          cases j₁ with
          | zero =>
            cases j₂ with
            | zero =>
              injection hL1 with e1; injection hR1 with e2; injection hL2 with e3; injection hR2 with e4
              subst e1; subst e2; subst e3; subst e4
              exact distMatch_refl _ _ _
            | succ j₂' =>
              injection hL1 with e1; injection hR1 with e2; subst e1; subst e2
              exact hcompat j₂' (by omega) n₂ m₂ hL2 hR2
          | succ j₁' =>
            cases j₂ with
            | zero =>
              injection hL2 with e1; injection hR2 with e2; subst e1; subst e2
              exact distMatch_symm (hcompat j₁' (by omega) n₁ m₁ hL1 hR1)
            | succ j₂' => exact hmono_compat j₁' j₂' (by omega) (by omega) n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
  | nat n m =>
    rw [hsi] at hok_i hx
    simp only [Slot.left, Slot.right, Slot.ok] at hok_i hx ⊢
    rcases (memV_zNat_iff x n).mp hx with ⟨n', hn', rfl⟩
    refine ⟨L, .nat n' (m - 1), rfl, (memV_zNat_iff _ m).mpr ⟨m - 1, by omega, rfl⟩, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact ⟨by omega, by omega⟩
      | succ j' => exact hmono_ok L (Nat.le_refl L) (by omega) j' (by omega)
    · intro j₁ j₂ h1 h2 n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
      have hcompat_pred : ∀ j' : Nat, j' < r → ∀ nj mj : Nat,
          (s j').largeL = some nj → (s j').largeR = some mj → distMatch (pow3 d) n' (m - 1) nj mj := by
        intro j' hj' nj mj hLj hRj δ hδ
        have hdm := hm.2 i j' hi hj' n m nj mj (by rw [hsi]; rfl) (by rw [hsi]; rfl) hLj hRj
        constructor
        · cases δ with
          | zero =>
            have := (hdm 1 (by omega)).2
            exact ⟨fun h => by omega, fun h => by omega⟩
          | succ δ' =>
            have := (hdm δ' (by omega)).1
            exact ⟨fun h => by omega, fun h => by omega⟩
        · have := (hdm (δ + 1) (by omega)).2
          exact ⟨fun h => by omega, fun h => by omega⟩
      cases j₁ with
      | zero =>
        cases j₂ with
        | zero =>
          injection hL1 with e1; injection hR1 with e2; injection hL2 with e3; injection hR2 with e4
          subst e1; subst e2; subst e3; subst e4
          exact distMatch_refl _ _ _
        | succ j₂' =>
          injection hL1 with e1; injection hR1 with e2; subst e1; subst e2
          exact hcompat_pred j₂' (by omega) n₂ m₂ hL2 hR2
      | succ j₁' =>
        cases j₂ with
        | zero =>
          injection hL2 with e1; injection hR2 with e2; subst e1; subst e2
          exact distMatch_symm (hcompat_pred j₁' (by omega) n₁ m₁ hL1 hR1)
        | succ j₂' => exact hmono_compat j₁' j₂' (by omega) (by omega) n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
  | pair k n m =>
    rw [hsi] at hok_i hx
    simp only [Slot.left, Slot.right, Slot.ok] at hok_i hx ⊢
    rcases (memV_pairNatV_iff x k n).mp hx with rfl | rfl
    · refine ⟨L, .pinned (zNatV (2 * k)), rfl, (memV_pairNatV_iff _ k m).mpr (Or.inl rfl), ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact Support.zNat hok_i.1
        | succ j' => exact hmono_ok L (Nat.le_refl L) (by omega) j' (by omega)
      · intro j₁ j₂ h1 h2 n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
        cases j₁ with
        | zero => cases hL1
        | succ j₁' =>
          cases j₂ with
          | zero => cases hL2
          | succ j₂' => exact hmono_compat j₁' j₂' (by omega) (by omega) n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
    · refine ⟨L, .nat n m, rfl, (memV_pairNatV_iff _ k m).mpr (Or.inr rfl), ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact ⟨by omega, by omega⟩
        | succ j' => exact hmono_ok L (Nat.le_refl L) (by omega) j' (by omega)
      · intro j₁ j₂ h1 h2 n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2
        have hcompat_same : ∀ j' : Nat, j' < r → ∀ nj mj : Nat,
            (s j').largeL = some nj → (s j').largeR = some mj → distMatch (pow3 d) n m nj mj := by
          intro j' hj' nj mj hLj hRj δ hδ
          exact hm.2 i j' hi hj' n m nj mj (by rw [hsi]; rfl) (by rw [hsi]; rfl) hLj hRj δ (by omega)
        cases j₁ with
        | zero =>
          cases j₂ with
          | zero =>
            injection hL1 with e1; injection hR1 with e2; injection hL2 with e3; injection hR2 with e4
            subst e1; subst e2; subst e3; subst e4
            exact distMatch_refl _ _ _
          | succ j₂' =>
            injection hL1 with e1; injection hR1 with e2; subst e1; subst e2
            exact hcompat_same j₂' (by omega) n₂ m₂ hL2 hR2
        | succ j₁' =>
          cases j₂ with
          | zero =>
            injection hL2 with e1; injection hR2 with e2; subst e1; subst e2
            exact distMatch_symm (hcompat_same j₁' (by omega) n₁ m₁ hL1 hR1)
          | succ j₂' => exact hmono_compat j₁' j₂' (by omega) (by omega) n₁ m₁ n₂ m₂ hL1 hR1 hL2 hR2

private lemma match_implies_ef :
    ∀ (d L r : Nat) (s : Nat → Slot), Match d L r s →
      EF d r (fun i => (s i).left) (fun i => (s i).right)
  | 0, _, _, _, hm => slot_ef0 hm
  | d + 1, L, r, s, hm => by
      have h0 := slot_ef0 hm
      simp only [EF] at h0 ⊢
      refine ⟨h0, fun i hi => ⟨?_, ?_⟩⟩
      · intro x hx
        rcases match_step_forth d L r s hm i hi x hx with ⟨L', sl, hxl, hxr, hm'⟩
        refine ⟨sl.right, hxr, ?_⟩
        have hef' := match_implies_ef d L' (r + 1) (extendEnv s sl) hm'
        have h1 : (fun j => (extendEnv s sl j).left) = extendEnv (fun j => (s j).left) x := by
          funext j; cases j with | zero => exact hxl | succ _ => rfl
        have h2 : (fun j => (extendEnv s sl j).right) = extendEnv (fun j => (s j).right) sl.right := by
          funext j; cases j <;> rfl
        rwa [h1, h2] at hef'
      · intro y hy
        have hms := match_swap hm
        have hy' : memV y (swapSlot (s i)).left := by rwa [swapSlot_left]
        rcases match_step_forth d L r (fun j => swapSlot (s j)) hms i hi y hy' with ⟨L', sl, hyl, hyr, hm'⟩
        have hm'' := match_swap hm'
        refine ⟨sl.right, by rwa [swapSlot_right] at hyr, ?_⟩
        have hef' := match_implies_ef d L' (r + 1) (fun j => swapSlot (extendEnv (fun k => swapSlot (s k)) sl j)) hm''
        have h1 : (fun j => (swapSlot (extendEnv (fun k => swapSlot (s k)) sl j)).left) =
            extendEnv (fun j => (s j).left) sl.right := by
          funext j
          cases j with
          | zero => exact swapSlot_left sl
          | succ j' =>
            simp only [extendEnv]
            rw [swapSlot_left, swapSlot_right]
        have h2 : (fun j => (swapSlot (extendEnv (fun k => swapSlot (s k)) sl j)).right) =
            extendEnv (fun j => (s j).right) y := by
          funext j
          cases j with
          | zero => simp only [extendEnv]; rw [swapSlot_right, hyl]
          | succ j' =>
            simp only [extendEnv]
            rw [swapSlot_right, swapSlot_left]
        rwa [h1, h2] at hef'

private lemma exists_env_support (r : Nat) (ρ : Nat → BZModel.Dom) :
    ∃ B : Nat, ∀ i : Nat, i < r → Support B (ρ i).val := by
  induction r with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ r ih =>
    rcases ih with ⟨B₁, hB₁⟩
    rcases exists_support (ρ r).property with ⟨B₂, hB₂⟩
    refine ⟨max B₁ B₂, fun i hi => ?_⟩
    by_cases hir : i < r
    · exact support_mono (Nat.le_max_left _ _) (hB₁ i hir)
    · have : i = r := by omega
      subst this
      exact support_mono (Nat.le_max_right _ _) hB₂

private lemma delta0_eventually_const_omega (φ : SetForm) (hD0 : IsDelta0 φ) (ρ : Nat → BZModel.Dom) :
    ∃ M : Nat, ∀ n₁ n₂ : Nat, M ≤ n₁ → M ≤ n₂ →
      (Sat BZModel (extendEnv ρ ⟨zNatV n₁, InBZ.zNat n₁⟩) φ ↔
       Sat BZModel (extendEnv ρ ⟨zNatV n₂, InBZ.zNat n₂⟩) φ) := by
  let r := maxFreeVar φ
  let d := qDepth φ
  rcases exists_env_support r ρ with ⟨B, hB⟩
  refine ⟨B + pow4 (d + 1) + 1, fun n₁ n₂ h1 h2 => ?_⟩
  let s : Nat → Slot := extendEnv (fun i => Slot.pinned (ρ i).val) (Slot.nat n₁ n₂)
  have hm : Match d B (r + 1) s := by
    refine ⟨fun i hi => ?_, fun i j hi hj a₁ b₁ a₂ b₂ hL1 hR1 hL2 hR2 => ?_⟩
    · cases i with
      | zero => exact ⟨by omega, by omega⟩
      | succ i' => exact hB i' (by omega)
    · cases i with
      | zero =>
        cases j with
        | zero =>
          injection hL1 with e1; injection hR1 with e2; injection hL2 with e3; injection hR2 with e4
          subst e1; subst e2; subst e3; subst e4
          exact distMatch_refl _ _ _
        | succ _ => cases hL2
      | succ _ => cases hL1
  have hef := match_implies_ef d B (r + 1) s hm
  have h1eq : (fun i => (extendEnv ρ ⟨zNatV n₁, InBZ.zNat n₁⟩ i).val) = fun i => (s i).left := by
    funext i; cases i <;> rfl
  have h2eq : (fun i => (extendEnv ρ ⟨zNatV n₂, InBZ.zNat n₂⟩ i).val) = fun i => (s i).right := by
    funext i; cases i <;> rfl
  rw [← h1eq, ← h2eq] at hef
  exact ef_sat_delta0 φ hD0 (r + 1) _ _ (Nat.le_succ r) hef

private lemma delta0_eventually_const_W (φ : SetForm) (hD0 : IsDelta0 φ) (ρ : Nat → BZModel.Dom) (k : Nat) :
    ∃ M : Nat, ∀ m₁ m₂ : Nat, M ≤ m₁ → M ≤ m₂ →
      (Sat BZModel (extendEnv ρ ⟨pairNatV k m₁, pairNatV_inBZ k m₁⟩) φ ↔
       Sat BZModel (extendEnv ρ ⟨pairNatV k m₂, pairNatV_inBZ k m₂⟩) φ) := by
  let r := maxFreeVar φ
  let d := qDepth φ
  rcases exists_env_support r ρ with ⟨B, hB⟩
  let L := max B (2 * k)
  refine ⟨L + pow4 (d + 1) + 1, fun m₁ m₂ h1 h2 => ?_⟩
  let s : Nat → Slot := extendEnv (fun i => Slot.pinned (ρ i).val) (Slot.pair k m₁ m₂)
  have hm : Match d L (r + 1) s := by
    refine ⟨fun i hi => ?_, fun i j hi hj a₁ b₁ a₂ b₂ hL1 hR1 hL2 hR2 => ?_⟩
    · cases i with
      | zero => exact ⟨Nat.le_max_right _ _, by omega, by omega⟩
      | succ i' => exact support_mono (Nat.le_max_left _ _) (hB i' (by omega))
    · cases i with
      | zero =>
        cases j with
        | zero =>
          injection hL1 with e1; injection hR1 with e2; injection hL2 with e3; injection hR2 with e4
          subst e1; subst e2; subst e3; subst e4
          exact distMatch_refl _ _ _
        | succ _ => cases hL2
      | succ _ => cases hL1
  have hef := match_implies_ef d L (r + 1) s hm
  have h1eq : (fun i => (extendEnv ρ ⟨pairNatV k m₁, pairNatV_inBZ k m₁⟩ i).val) = fun i => (s i).left := by
    funext i; cases i <;> rfl
  have h2eq : (fun i => (extendEnv ρ ⟨pairNatV k m₂, pairNatV_inBZ k m₂⟩ i).val) = fun i => (s i).right := by
    funext i; cases i <;> rfl
  rw [← h1eq, ← h2eq] at hef
  exact ef_sat_delta0 φ hD0 (r + 1) _ _ (Nat.le_succ r) hef

private lemma inBZ_fin_sep (f : Nat → VObj) (hf : ∀ n, InBZ (f n)) (P : VObj → Prop) :
    ∀ M : Nat, ∃ s : VObj, InBZ s ∧ ∀ x : VObj, memV x s ↔ ∃ n : Nat, n < M ∧ x = f n ∧ P (f n)
  | 0 => ⟨zNatV 0, InBZ.zNat 0, fun x => by
      constructor
      · intro hx; rcases (memV_zNat_iff x 0).mp hx with ⟨m, hm, _⟩; exact absurd hm (Nat.succ_ne_zero m)
      · rintro ⟨n, hn, _⟩; exact absurd hn (Nat.not_lt_zero n)⟩
  | M + 1 => by
      rcases inBZ_fin_sep f hf P M with ⟨s, hsIn, hs⟩
      by_cases hPM : P (f M)
      · rcases zModel_single (f M) with ⟨u, hu⟩
        rcases zModel_unionBin s u with ⟨t, ht⟩
        refine ⟨t, InBZ.union hsIn (InBZ.single (hf M) hu) ht, fun x => ?_⟩
        rw [ht x, hs x, hu x]
        constructor
        · rintro (⟨n, hn, rfl, hP⟩ | rfl)
          · exact ⟨n, Nat.lt_succ_of_lt hn, rfl, hP⟩
          · exact ⟨M, Nat.lt_succ_self M, rfl, hPM⟩
        · rintro ⟨n, hn, rfl, hP⟩
          by_cases hlt : n < M
          · exact Or.inl ⟨n, hlt, rfl, hP⟩
          · have : n = M := by omega
            subst this; exact Or.inr rfl
      · refine ⟨s, hsIn, fun x => ?_⟩
        rw [hs x]
        constructor
        · rintro ⟨n, hn, rfl, hP⟩; exact ⟨n, Nat.lt_succ_of_lt hn, rfl, hP⟩
        · rintro ⟨n, hn, rfl, hP⟩
          by_cases hlt : n < M
          · exact ⟨n, hlt, rfl, hP⟩
          · have : n = M := by omega
            subst this; exact absurd hP hPM

private lemma bzModel_delta0Sep : SatisfiesDelta0Sep BZModel := by
  intro φ ρ b hD0
  let P : VObj → Prop := fun x => ∃ hx : InBZ x, Sat BZModel (extendEnv ρ ⟨x, hx⟩) φ
  have hP_iff : ∀ x : BZModel.Dom, P x.val ↔ Sat BZModel (extendEnv ρ x) φ := by
    intro x
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.property, h⟩⟩
  have hsep_all : ∀ {v : VObj}, InBZ v →
      ∃ s : VObj, InBZ s ∧ ∀ x : VObj, memV x s ↔ memV x v ∧ P x := by
    intro v hv
    induction hv with
    | zNat n =>
      cases n with
      | zero =>
        refine ⟨zNatV 0, InBZ.zNat 0, fun x => ?_⟩
        constructor
        · intro hx; rcases (memV_zNat_iff x 0).mp hx with ⟨m, hm, _⟩; exact absurd hm (Nat.succ_ne_zero m)
        · rintro ⟨hx, _⟩; exact hx
      | succ k =>
        by_cases hPk : P (zNatV k)
        · refine ⟨zNatV (k + 1), InBZ.zNat (k + 1), fun x => ?_⟩
          constructor
          · intro hx
            rcases (memV_zNat_iff x (k + 1)).mp hx with ⟨m, hm, rfl⟩
            have : m = k := Nat.succ.inj hm; subst this
            exact ⟨hx, hPk⟩
          · exact fun h => h.1
        · refine ⟨zNatV 0, InBZ.zNat 0, fun x => ?_⟩
          constructor
          · intro hx; rcases (memV_zNat_iff x 0).mp hx with ⟨m, hm, _⟩; exact absurd hm (Nat.succ_ne_zero m)
          · rintro ⟨hx, hPx⟩
            rcases (memV_zNat_iff x (k + 1)).mp hx with ⟨m, hm, rfl⟩
            have : m = k := Nat.succ.inj hm; subst this
            exact absurd hPx hPk
    | cofinOmega N =>
      rcases delta0_eventually_const_omega φ hD0 ρ with ⟨M₀, hM₀⟩
      let M := max N M₀
      rcases inBZ_fin_sep zNatV InBZ.zNat (fun x => (∃ n, N ≤ n ∧ x = zNatV n) ∧ P x) M with ⟨sf, hsfIn, hsf⟩
      by_cases hPM : P (zNatV M)
      · rcases zModel_unionBin sf (cofinOmegaV M) with ⟨s, hs⟩
        refine ⟨s, InBZ.union hsfIn (InBZ.cofinOmega M) hs, fun x => ?_⟩
        rw [hs x, hsf x, memV_cofinOmega_iff, memV_cofinOmega_iff]
        constructor
        · rintro (⟨n, _, rfl, ⟨⟨n', hn', hnn'⟩, hP⟩⟩ | ⟨n, hn, rfl⟩)
          · have := zNatV_injective hnn'; subst this
            exact ⟨⟨n, hn', rfl⟩, hP⟩
          · refine ⟨⟨n, by omega, rfl⟩, InBZ.zNat n, ?_⟩
            rcases hPM with ⟨_, hsatM⟩
            exact (hM₀ M n (by omega) (by omega)).mp hsatM
        · rintro ⟨⟨n, hn, rfl⟩, hP⟩
          by_cases hlt : n < M
          · exact Or.inl ⟨n, hlt, rfl, ⟨n, hn, rfl⟩, hP⟩
          · exact Or.inr ⟨n, by omega, rfl⟩
      · refine ⟨sf, hsfIn, fun x => ?_⟩
        rw [hsf x, memV_cofinOmega_iff]
        constructor
        · rintro ⟨n, _, rfl, ⟨n', hn', hnn'⟩, hP⟩
          have := zNatV_injective hnn'; subst this
          exact ⟨⟨n, hn', rfl⟩, hP⟩
        · rintro ⟨⟨n, hn, rfl⟩, hP⟩
          by_cases hlt : n < M
          · exact ⟨n, hlt, rfl, ⟨n, hn, rfl⟩, hP⟩
          · rcases hP with ⟨_, hsatn⟩
            exact absurd ⟨InBZ.zNat M, (hM₀ M n (by omega) (by omega)).mpr hsatn⟩ hPM
    | cofinW k N =>
      rcases delta0_eventually_const_W φ hD0 ρ k with ⟨M₀, hM₀⟩
      let M := max (max (2 * k + 1) N) M₀
      rcases inBZ_fin_sep (pairNatV k) (pairNatV_inBZ k)
        (fun x => (∃ m, 2 * k < m ∧ N ≤ m ∧ x = pairNatV k m) ∧ P x) M with ⟨sf, hsfIn, hsf⟩
      by_cases hPM : P (pairNatV k M)
      · rcases zModel_unionBin sf (cofinWV k M) with ⟨s, hs⟩
        refine ⟨s, InBZ.union hsfIn (InBZ.cofinW k M) hs, fun x => ?_⟩
        rw [hs x, hsf x, memV_cofinWV_iff, memV_cofinWV_iff]
        constructor
        · rintro (⟨m, _, rfl, ⟨⟨m', hlt', hge', hmm'⟩, hP⟩⟩ | ⟨m, hlt, hge, rfl⟩)
          · exact ⟨⟨m', hlt', hge', hmm'⟩, hP⟩
          · refine ⟨⟨m, hlt, by omega, rfl⟩, pairNatV_inBZ k m, ?_⟩
            rcases hPM with ⟨_, hsatM⟩
            exact (hM₀ M m (by omega) (by omega)).mp hsatM
        · rintro ⟨⟨m, hlt, hge, rfl⟩, hP⟩
          by_cases hltM : m < M
          · exact Or.inl ⟨m, hltM, rfl, ⟨m, hlt, hge, rfl⟩, hP⟩
          · exact Or.inr ⟨m, hlt, by omega, rfl⟩
      · refine ⟨sf, hsfIn, fun x => ?_⟩
        rw [hsf x, memV_cofinWV_iff]
        constructor
        · rintro ⟨m, _, rfl, ⟨m', hlt', hge', hmm'⟩, hP⟩
          exact ⟨⟨m', hlt', hge', hmm'⟩, hP⟩
        · rintro ⟨⟨m, hlt, hge, rfl⟩, hP⟩
          by_cases hltM : m < M
          · exact ⟨m, hltM, rfl, ⟨m, hlt, hge, rfl⟩, hP⟩
          · rcases hP with ⟨_, hsatm⟩
            exact absurd ⟨pairNatV_inBZ k M, (hM₀ M m (by omega) (by omega)).mpr hsatm⟩ hPM
    | @single a s ha hs _ =>
      by_cases hPa : P a
      · refine ⟨s, InBZ.single ha hs, fun x => ?_⟩
        rw [hs x]
        exact ⟨fun h => ⟨h, h ▸ hPa⟩, fun h => h.1⟩
      · refine ⟨zNatV 0, InBZ.zNat 0, fun x => ?_⟩
        constructor
        · intro hx; rcases (memV_zNat_iff x 0).mp hx with ⟨m, hm, _⟩; exact absurd hm (Nat.succ_ne_zero m)
        · rintro ⟨hx, hPx⟩; rw [(hs x).mp hx] at hPx; exact absurd hPx hPa
    | @union a b u _ _ hu iha ihb =>
      rcases iha with ⟨sa, hsaIn, hsa⟩
      rcases ihb with ⟨sb, hsbIn, hsb⟩
      rcases zModel_unionBin sa sb with ⟨sab, hsab⟩
      refine ⟨sab, InBZ.union hsaIn hsbIn hsab, fun x => ?_⟩
      rw [hsab x, hsa x, hsb x, hu x]
      exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩),
             fun ⟨h1, h2⟩ => h1.elim (fun ha => Or.inl ⟨ha, h2⟩) (fun hb => Or.inr ⟨hb, h2⟩)⟩
  rcases hsep_all b.property with ⟨s, hsIn, hs⟩
  refine ⟨⟨s, hsIn⟩, fun x => ?_⟩
  change memV x.val s ↔ memV x.val b.val ∧ Sat BZModel (extendEnv ρ x) φ
  rw [hs x.val, hP_iff x]

/-! ## Section 6: The `Σ₁`-Definable Bounded Proper Class `evenClass` in `BZModel` -/

-- `evenFormula`: with `x = var 0` and `ω = var 1`:
-- `∃ w, x ∈ ω ∧ (∃ y ∈ w, y = y) ∧
--       (∀ y ∈ w, x ∈ y ∧ (∀ u ∈ y, u ∈ ω) ∧ (∃ u ∈ y, u ≠ x) ∧
--         (∀ u₁ ∈ y, ∀ u₂ ∈ y, u₁ = x ∨ u₂ = x ∨ u₁ = u₂)) ∧
--       (∀ y ∈ w, ∀ u ∈ y, u ≠ x → ∃ z ∈ w, ∃ v ∈ z, v ≠ x ∧ u ∈ v)`
-- De Bruijn indices:
--   under `∃ w`: w=0, x=1, ω=2
--   under `∀ y ∈ w`: y=0, w=1, x=2, ω=3
--   under `∀ u ∈ y` / `∃ u ∈ y`: u=0, y=1, w=2, x=3, ω=4
--   under `∀ u₁ ∈ y, ∀ u₂ ∈ y`: u₂=0, u₁=1, y=2, w=3, x=4, ω=5
--   under `∀ y ∈ w, ∀ u ∈ y, ∃ z ∈ w`: z=0, u=1, y=2, w=3, x=4, ω=5
--   under `∀ y ∈ w, ∀ u ∈ y, ∃ z ∈ w, ∃ v ∈ z`: v=0, z=1, u=2, y=3, w=4, x=5, ω=6
private def evenFormula : SetForm :=
  .ex (.and (.mem 1 2)
    (.and (.bex 0 (.eq 0 0))
    (.and (.ball 0 (.and (.mem 2 0)
            (.and (.ball 0 (.mem 0 4))
            (.and (.bex 0 (.imp (.eq 0 3) .bot))
                  (.ball 0 (.ball 1 (.or (.eq 1 4) (.or (.eq 0 4) (.eq 1 0)))))))))
          (.ball 0 (.ball 0 (.imp (.imp (.eq 0 3) .bot)
            (.bex 2 (.bex 0 (.and (.imp (.eq 0 5) .bot) (.mem 2 0))))))))))

private lemma evenFormula_isSigma1 : IsSigma1 evenFormula := by
  simp [evenFormula, IsSigma1, IsDelta0]

private lemma inBZ_fin_or_cofin_zNat {v : VObj} (hv : InBZ v) :
    ∃ M : Nat, (∀ n : Nat, M ≤ n → memV (zNatV n) v) ∨ (∀ n : Nat, M ≤ n → ¬ memV (zNatV n) v) := by
  rcases exists_support hv with ⟨B, hB⟩
  refine ⟨B + 1, ?_⟩
  by_cases h : memV (zNatV (B + 1)) v
  · left
    intro n hn
    exact (support_zNat_mem_const hB (Nat.lt_succ_self B) (by omega)).mp h
  · right
    intro n hn hmem
    exact h ((support_zNat_mem_const hB (Nat.lt_succ_self B) (by omega)).mpr hmem)

private lemma sat_evenFormula (x : BZModel.Dom) :
    Sat BZModel (extendEnv (fun _ => omegaBZ) x) evenFormula ↔ evenClass x := by
  simp only [evenFormula, Sat, extendEnv, BZModel, omegaBZ, evenClass]
  constructor
  · rintro ⟨w, hxo, ⟨y₀, hy₀w, _⟩, hpair, hsucc⟩
    rcases (memV_omega_iff x.val).mp hxo with ⟨n, hxn⟩
    by_cases heven : n % 2 = 0
    · exact ⟨n / 2, by rw [hxn]; congr 1; omega⟩
    · exfalso
      let k := n / 2
      have hn : n = 2 * k + 1 := by omega
      have hxk : x.val = zNatV (2 * k + 1) := by rw [hxn, hn]
      rcases exists_support w.property with ⟨B, hB⟩
      rcases hpair y₀ hy₀w with ⟨_, hy₀sub, ⟨u₀, hu₀y₀, hu₀ne⟩, _⟩
      rcases (memV_omega_iff u₀.val).mp (hy₀sub u₀ hu₀y₀) with ⟨m₀, hm₀⟩
      have hchain : ∀ t : Nat, ∃ y : BZModel.Dom, memV y.val w.val ∧
          memV (zNatV (m₀ + t)) y.val ∧ m₀ + t ≠ 2 * k + 1 := by
        intro t
        induction t with
        | zero =>
          refine ⟨y₀, hy₀w, by simpa [hm₀] using hu₀y₀, ?_⟩
          intro hEq
          apply hu₀ne
          apply Subtype.ext
          have hEq' : m₀ = 2 * k + 1 := by omega
          rw [hm₀, hxk, hEq']
        | succ t ih =>
          rcases ih with ⟨y, hyw, hmy, hne⟩
          have hmtIn : InBZ (zNatV (m₀ + t)) := InBZ.zNat (m₀ + t)
          have huNe : (⟨zNatV (m₀ + t), hmtIn⟩ : BZModel.Dom) ≠ x := by
            intro hEq
            have hval : zNatV (m₀ + t) = zNatV (2 * k + 1) := (congrArg Subtype.val hEq).trans hxk
            exact hne (zNatV_injective hval)
          rcases hsucc y hyw ⟨zNatV (m₀ + t), hmtIn⟩ hmy huNe with ⟨z, hzw, v, hvz, hvne, huv⟩
          rcases hpair z hzw with ⟨_, hzsub, _, _⟩
          rcases (memV_omega_iff v.val).mp (hzsub v hvz) with ⟨mv, hmv⟩
          have hmem' : memV (zNatV (m₀ + t)) (zNatV mv) := hmv ▸ huv
          rcases (memV_zNat_iff _ mv).mp hmem' with ⟨r, hr, hreq⟩
          have hrm : r = m₀ + t := (zNatV_injective hreq).symm
          have hmv_eq : mv = m₀ + (t + 1) := by omega
          refine ⟨z, hzw, ?_, ?_⟩
          · rw [← hmv_eq, ← hmv]; exact hvz
          · intro hEq
            apply hvne
            apply Subtype.ext
            rw [hmv, hmv_eq, hEq, hxk]
      let M := max (B + 2) (2 * k + 2)
      rcases hchain M with ⟨y, hyw, hmy, _⟩
      rcases hpair y hyw with ⟨hxy, _, _, htwo⟩
      have hodd : memV (zNatV (2 * k + 1)) y.val := hxk ▸ hxy
      rcases support_mem_cases hB hyw with hsup | ⟨r, _, hyr, _⟩ | ⟨j, r, hj, hr, hyr, _⟩
      · have hsucc_mem : memV (zNatV (m₀ + M + 1)) y.val :=
          (support_zNat_mem_const hsup (by omega : B + 1 < m₀ + M) (by omega : B + 1 < m₀ + M + 1)).mp hmy
        have hdisj := htwo ⟨zNatV (m₀ + M), InBZ.zNat _⟩ hmy ⟨zNatV (m₀ + M + 1), InBZ.zNat _⟩ hsucc_mem
        rcases hdisj with e1 | e2 | e3
        · have := zNatV_injective ((congrArg Subtype.val e1).trans hxk); omega
        · have := zNatV_injective ((congrArg Subtype.val e2).trans hxk); omega
        · have := zNatV_injective (congrArg Subtype.val e3); omega
      · rw [hyr] at hodd hmy
        rcases (memV_zNat_iff _ r).mp hodd with ⟨a, ha, hae⟩
        rcases (memV_zNat_iff _ r).mp hmy with ⟨b, hb, hbe⟩
        have := zNatV_injective hae; have := zNatV_injective hbe; omega
      · rw [hyr] at hodd hmy
        rcases (memV_pairNatV_iff _ j r).mp hodd with e1 | e1 <;>
        rcases (memV_pairNatV_iff _ j r).mp hmy with e2 | e2 <;>
        (have := zNatV_injective e1; have := zNatV_injective e2; omega)
  · rintro ⟨k, hxk⟩
    refine ⟨⟨cofinWV k 0, InBZ.cofinW k 0⟩, (memV_omega_iff _).mpr ⟨2 * k, hxk⟩, ?_, ?_, ?_⟩
    · exact ⟨⟨pairNatV k (2 * k + 1), pairNatV_inBZ k (2 * k + 1)⟩,
        (memV_cofinWV_iff _ k 0).mpr ⟨2 * k + 1, by omega, Nat.zero_le _, rfl⟩, trivial⟩
    · intro y hy
      rcases (memV_cofinWV_iff y.val k 0).mp hy with ⟨m, hlt, _, hym⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hxk, hym]; exact (memV_pairNatV_iff _ k m).mpr (Or.inl rfl)
      · intro u hu
        rw [hym] at hu
        rcases (memV_pairNatV_iff u.val k m).mp hu with he | he
        · exact (memV_omega_iff _).mpr ⟨2 * k, he⟩
        · exact (memV_omega_iff _).mpr ⟨m, he⟩
      · refine ⟨⟨zNatV m, InBZ.zNat m⟩, hym.symm ▸ (memV_pairNatV_iff _ k m).mpr (Or.inr rfl), ?_⟩
        intro hEq
        have := zNatV_injective ((congrArg Subtype.val hEq).trans hxk)
        omega
      · intro u₁ hu₁ u₂ hu₂
        rw [hym] at hu₁ hu₂
        rcases (memV_pairNatV_iff u₁.val k m).mp hu₁ with e1 | e1
        · exact Or.inl (Subtype.ext (e1.trans hxk.symm))
        · rcases (memV_pairNatV_iff u₂.val k m).mp hu₂ with e2 | e2
          · exact Or.inr (Or.inl (Subtype.ext (e2.trans hxk.symm)))
          · exact Or.inr (Or.inr (Subtype.ext (e1.trans e2.symm)))
    · intro y hy u hu hune
      rcases (memV_cofinWV_iff y.val k 0).mp hy with ⟨m, hlt, _, hym⟩
      rw [hym] at hu
      rcases (memV_pairNatV_iff u.val k m).mp hu with he | he
      · exact absurd (Subtype.ext (he.trans hxk.symm)) hune
      · refine ⟨⟨pairNatV k (m + 1), pairNatV_inBZ k (m + 1)⟩,
          (memV_cofinWV_iff _ k 0).mpr ⟨m + 1, by omega, Nat.zero_le _, rfl⟩,
          ⟨zNatV (m + 1), InBZ.zNat (m + 1)⟩,
          (memV_pairNatV_iff _ k (m + 1)).mpr (Or.inr rfl), ?_, ?_⟩
        · intro hEq
          have := zNatV_injective ((congrArg Subtype.val hEq).trans hxk)
          omega
        · rw [he]
          exact (memV_zNat_iff _ (m + 1)).mpr ⟨m, rfl, rfl⟩

private lemma evenClass_sigma1 : IsSigma1Class BZModel evenClass :=
  ⟨evenFormula, fun _ => omegaBZ, evenFormula_isSigma1, fun x => (sat_evenFormula x).symm⟩

private lemma evenClass_bounded : IsBoundedClass BZModel evenClass :=
  ⟨omegaBZ, fun x ⟨k, hxk⟩ => (memV_omega_iff x.val).mpr ⟨2 * k, hxk⟩⟩

private lemma evenClass_not_set : ¬ IsSet BZModel evenClass := by
  rintro ⟨s, hs⟩
  rcases inBZ_fin_or_cofin_zNat s.property with ⟨M, hcofin | hfin⟩
  · have hmem : memV (zNatV (2 * M + 1)) s.val := hcofin (2 * M + 1) (by omega)
    rcases (hs ⟨zNatV (2 * M + 1), InBZ.zNat (2 * M + 1)⟩).mp hmem with ⟨k, hk⟩
    have := zNatV_injective hk; omega
  · have hnot : ¬ memV (zNatV (2 * M)) s.val := hfin (2 * M) (by omega)
    exact hnot ((hs ⟨zNatV (2 * M), InBZ.zNat (2 * M)⟩).mpr ⟨M, rfl⟩)

private lemma evenClass_proper : IsProperClass BZModel evenClass :=
  ⟨⟨evenFormula, fun _ => omegaBZ, fun x => (sat_evenFormula x).symm⟩, evenClass_not_set⟩

private lemma bzModel_not_fullSep : ¬ SatisfiesFullSep BZModel := by
  intro hFull
  exact evenClass_not_set ((fullSep_laws BZModel hFull).1 evenClass evenClass_proper.1 evenClass_bounded)

/-! ## Section 7: Final Assembly (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_320236.main :=
  ⟨fullSep_laws,
   delta0Sep_law,
   replacement_law,
   ⟨zModel_ext, zModel_empty, zModel_pairing, zModel_union, zModel_powerSet, zModel_infinity, zModel_fullSep⟩,
   ⟨iterPowOmega_definable, ⟨iterPowOmega_definable, iterPowOmega_not_set⟩, iterPowOmega_not_bounded, zModel_not_replacement⟩,
   ⟨bzModel_ext, bzModel_empty, bzModel_pairing, bzModel_union, bzModel_infinity, bzModel_delta0Sep⟩,
   ⟨evenClass_sigma1, evenClass_bounded, evenClass_proper, bzModel_not_fullSep⟩⟩
