import OMAStatements.S_mo_261656

/-!
# Proof for `mo-261656`: Proper Regular Semistable Compactification of `Spec(Z_p[x_0, ..., x_d]/(x_0 ... x_d - p))`

First-principles proof of `OMA.S_mo_261656.main` using only `Mathlib.Init`.
-/

open OMA.S_mo_261656

/-! ## Section 1: Finite Sums and Part 1 (Obstruction to Naive Homogenization) -/

private theorem finSumNat_congr : ∀ {n : Nat} (f g : Fin n → Nat),
    (∀ i, f i = g i) → finSumNat f = finSumNat g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    dsimp only [finSumNat]
    rw [finSumNat_congr (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSumNat_const : ∀ (n c : Nat), finSumNat (fun _ : Fin n => c) = n * c
  | 0, c => (Nat.zero_mul c).symm
  | m + 1, c => by
    dsimp only [finSumNat]
    rw [finSumNat_const m c, Nat.succ_mul]

private theorem finSumNat_zero (n : Nat) : finSumNat (fun _ : Fin n => 0) = 0 := by
  rw [finSumNat_const, Nat.mul_zero]

private theorem finSumNat_prefix_ones (d : Nat) :
    finSumNat (fun i : Fin (d + 2) => if i.val < d then 1 else 0) = d := by
  change (finSumNat (fun i : Fin d => if i.val < d then 1 else 0) +
          (if d < d then 1 else 0)) + (if d + 1 < d then 1 else 0) = d
  rw [if_neg (by omega), if_neg (by omega), Nat.add_zero]
  rw [finSumNat_congr (fun i : Fin d => if i.val < d then 1 else 0) (fun _ : Fin d => 1)
        (fun i => if_pos i.isLt)]
  rw [finSumNat_const, Nat.mul_one]

private theorem finSumNat_tail_deg (d : Nat) :
    finSumNat (fun i : Fin (d + 2) => if i.val = d then d + 1 else if i.val = d + 1 then 1 else 0) = d + 2 := by
  change (finSumNat (fun i : Fin d => if i.val = d then d + 1 else if i.val = d + 1 then 1 else 0) +
          (if d = d then d + 1 else if d = d + 1 then 1 else 0)) +
          (if d + 1 = d then d + 1 else if d + 1 = d + 1 then 1 else 0) = d + 2
  rw [if_pos rfl, if_neg (by omega), if_pos rfl]
  rw [finSumNat_congr
        (fun i : Fin d => if i.val = d then d + 1 else if i.val = d + 1 then 1 else 0)
        (fun _ : Fin d => 0)
        (fun i => by rw [if_neg (by omega), if_neg (by omega)])]
  rw [finSumNat_zero]
  omega

private theorem part1_naive_homog :
    ¬ InMaxIdealSq (naiveHomogChart 1) ∧
    ∀ d : Nat, 2 ≤ d → InMaxIdealSq (naiveHomogChart d) := by
  constructor
  · intro h
    have hmem : { coeff := (1 : Int), exp := fun i : Fin 3 => if i.val < 1 then 1 else 0 } ∈ naiveHomogChart 1 :=
      List.Mem.head _
    have hdeg := h _ hmem (by decide)
    dsimp only [totalDeg] at hdeg
    rw [finSumNat_prefix_ones 1] at hdeg
    omega
  · intro d hd t ht _
    dsimp only [naiveHomogChart] at ht
    cases ht with
    | head _ =>
      dsimp only [totalDeg]
      rw [finSumNat_prefix_ones d]
      exact hd
    | tail _ ht2 =>
      cases ht2 with
      | head _ =>
        dsimp only [totalDeg]
        rw [finSumNat_tail_deg d]
        omega
      | tail _ ht3 =>
        cases ht3

/-! ## Section 2: `finSum` Algebra, Vector Operations, and SNC Chart Equation -/

private theorem finSum_congr : ∀ {n : Nat} (f g : Fin n → Int),
    (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    dsimp only [finSum]
    rw [finSum_congr (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_zero : ∀ {n : Nat}, finSum (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | m + 1 => by
    dsimp only [finSum]
    rw [@finSum_zero m]
    rfl

private theorem finSum_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    dsimp only [finSum]
    rw [finSum_add (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

private theorem finSum_sub : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i - g i) = finSum f - finSum g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    dsimp only [finSum]
    rw [finSum_sub (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

private theorem finSum_single : ∀ {n : Nat} (j : Fin n) (f : Fin n → Int),
    (∀ i, i ≠ j → f i = 0) → finSum f = f j
  | 0, j, _, _ => Fin.elim0 j
  | m + 1, j, f, h => by
    dsimp only [finSum]
    by_cases hjm : j.val = m
    · have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
      subst hjeq
      have h0 : finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        rw [finSum_congr _ (fun _ => 0) (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega))]
        exact finSum_zero
      rw [h0, Int.zero_add]
    · have hlt : j.val < m := by omega
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := h ⟨m, Nat.lt_succ_self m⟩ (by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      rw [hlast, Int.add_zero]
      exact finSum_single ⟨j.val, hlt⟩ (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi => by
        apply h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        intro heq; apply hi; exact Fin.ext (by have := congrArg Fin.val heq; exact this))

private theorem finSum_two : ∀ {n : Nat} (a b : Fin n), a ≠ b → ∀ (f : Fin n → Int),
    (∀ i, i ≠ a → i ≠ b → f i = 0) → finSum f = f a + f b
  | 0, a, _, _, _, _ => Fin.elim0 a
  | m + 1, a, b, hab, f, h => by
    have hsplit : ∀ i : Fin (m + 1),
        f i = (if i = a then f a else 0) + (if i = b then f b else 0) := by
      intro i
      by_cases hia : i = a
      · subst hia; rw [if_pos rfl, if_neg hab, Int.add_zero]
      · by_cases hib : i = b
        · subst hib; rw [if_neg hia, if_pos rfl, Int.zero_add]
        · rw [if_neg hia, if_neg hib, Int.add_zero, h i hia hib]
    rw [finSum_congr _ _ hsplit, finSum_add]
    rw [finSum_single a (fun i => if i = a then f a else 0) (fun i hi => if_neg hi)]
    rw [finSum_single b (fun i => if i = b then f b else 0) (fun i hi => if_neg hi)]
    rw [if_pos rfl, if_pos rfl]

private theorem finSum_eq_if_agree_except_two {n : Nat} (a b : Fin n) (hab : a ≠ b) (f g : Fin n → Int)
    (hother : ∀ i, i ≠ a → i ≠ b → f i = g i)
    (hpair : f a + f b = g a + g b) :
    finSum f = finSum g := by
  have hdiff : finSum (fun i => f i - g i) = 0 := by
    rw [finSum_two a b hab (fun i => f i - g i) (fun i hia hib => by rw [hother i hia hib, Int.sub_self])]
    omega
  rw [finSum_sub] at hdiff
  omega

private def vecAdd {d : Nat} (u v : Vec d) : Vec d :=
  fun k => u k + v k

private def vecSub {d : Nat} (u v : Vec d) : Vec d :=
  fun k => u k - v k

private theorem vecAdd_comm {d : Nat} (u v : Vec d) : vecAdd u v = vecAdd v u := by
  funext k; dsimp only [vecAdd]; omega

private theorem dot_add_right {d : Nat} (u v w : Vec d) :
    dot u (vecAdd v w) = dot u v + dot u w := by
  dsimp only [dot, vecAdd]
  rw [finSum_congr _ (fun k => u k * v k + u k * w k) (fun k => Int.mul_add _ _ _)]
  exact finSum_add _ _

private theorem dot_sub_left {d : Nat} (u v w : Vec d) :
    dot (vecSub u v) w = dot u w - dot v w := by
  dsimp only [dot, vecSub]
  rw [finSum_congr _ (fun k => u k * w k - v k * w k) (fun k => Int.sub_mul _ _ _)]
  exact finSum_sub _ _

/-- Decidable equality on `Vec d` without `Classical.choice`. -/
private def vecEqAux {d : Nat} (u v : Vec d) : ∀ k : Nat, k ≤ d + 1 → Bool
  | 0, _ => true
  | m + 1, hm => vecEqAux u v m (Nat.le_of_lt hm) && decide (u ⟨m, hm⟩ = v ⟨m, hm⟩)

private theorem vecEqAux_true_iff {d : Nat} (u v : Vec d) :
    ∀ (k : Nat) (hk : k ≤ d + 1),
      vecEqAux u v k hk = true ↔ ∀ i : Fin (d + 1), i.val < k → u i = v i
  | 0, _ => by
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | m + 1, hm => by
    dsimp only [vecEqAux]
    rw [Bool.and_eq_true, decide_eq_true_eq, vecEqAux_true_iff u v m (Nat.le_of_lt hm)]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases him : i.val = m
      · have hieq : i = ⟨m, hm⟩ := Fin.ext him
        rw [hieq]; exact h2
      · exact h1 i (by omega)
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨m, hm⟩ (Nat.lt_succ_self m)⟩

private def vecEqB {d : Nat} (u v : Vec d) : Bool :=
  vecEqAux u v (d + 1) (Nat.le_refl (d + 1))

private theorem vecEqB_true_iff {d : Nat} (u v : Vec d) : vecEqB u v = true ↔ u = v := by
  dsimp only [vecEqB]
  rw [vecEqAux_true_iff]
  constructor
  · intro h; funext i; exact h i i.isLt
  · intro h i _; rw [h]

private def findRayAux {d : Nat} (rays : Fin (d + 1) → Vec d) (u : Vec d) :
    ∀ k : Nat, k ≤ d + 1 → Option (Fin (d + 1))
  | 0, _ => none
  | m + 1, hm =>
    if vecEqB (rays ⟨m, hm⟩) u then some ⟨m, hm⟩
    else findRayAux rays u m (Nat.le_of_lt hm)

private theorem findRayAux_some {d : Nat} (rays : Fin (d + 1) → Vec d) (u : Vec d) :
    ∀ (k : Nat) (hk : k ≤ d + 1) (idx : Fin (d + 1)),
      findRayAux rays u k hk = some idx → rays idx = u
  | 0, _, _, h => by cases h
  | m + 1, hm, idx, h => by
    dsimp only [findRayAux] at h
    cases heq : vecEqB (rays ⟨m, hm⟩) u
    · rw [heq] at h; exact findRayAux_some rays u m (Nat.le_of_lt hm) idx h
    · rw [heq] at h
      injection h with hidx
      rw [← hidx]
      exact (vecEqB_true_iff _ _).mp heq

private theorem findRayAux_none {d : Nat} (rays : Fin (d + 1) → Vec d) (u : Vec d) :
    ∀ (k : Nat) (hk : k ≤ d + 1),
      findRayAux rays u k hk = none → ∀ i : Fin (d + 1), i.val < k → rays i ≠ u
  | 0, _, _, i, hi => by omega
  | m + 1, hm, h, i, hi => by
    dsimp only [findRayAux] at h
    cases heq : vecEqB (rays ⟨m, hm⟩) u
    · rw [heq] at h
      by_cases him : i.val = m
      · have hieq : i = ⟨m, hm⟩ := Fin.ext him
        rw [hieq]
        intro hEq
        have htrue := (vecEqB_true_iff (rays ⟨m, hm⟩) u).mpr hEq
        rw [heq] at htrue; cases htrue
      · exact findRayAux_none rays u m (Nat.le_of_lt hm) h i (by omega)
    · rw [heq] at h; cases h

private def findRay {d : Nat} (rays : Fin (d + 1) → Vec d) (u : Vec d) : Option (Fin (d + 1)) :=
  findRayAux rays u (d + 1) (Nat.le_refl (d + 1))

private theorem findRay_some {d : Nat} (rays : Fin (d + 1) → Vec d) (u : Vec d) (idx : Fin (d + 1))
    (h : findRay rays u = some idx) : rays idx = u :=
  findRayAux_some rays u (d + 1) (Nat.le_refl _) idx h

private theorem findRay_none {d : Nat} (rays : Fin (d + 1) → Vec d) (u : Vec d)
    (h : findRay rays u = none) : ∀ i : Fin (d + 1), rays i ≠ u :=
  fun i => findRayAux_none rays u (d + 1) (Nat.le_refl _) h i i.isLt

/-- Unimodularity + semistability immediately yields the exact SNC chart equation
`∑_{h(v_i) = 1} w_i = h^*`, corresponding to `R[y_0,...,y_d] / (∏_{h(v_i)=1} y_i - π)`. -/
private theorem cone_chartEqIsSNC {d : Nat} (σ : UnimodularCone d) (hss : ConeSemistable d σ) :
    ChartEqIsSNC d σ := by
  intro k
  have h1 := σ.rays_dual ⟨d, Nat.lt_succ_self d⟩ k
  have hcongr : finSum (fun i : Fin (d + 1) => if height (σ.rays i) = 1 then σ.dual i k else 0) =
      finSum (fun i : Fin (d + 1) => σ.rays i ⟨d, Nat.lt_succ_self d⟩ * σ.dual i k) := by
    apply finSum_congr; intro i
    rcases hss.1 i with h0 | h1'
    · have hne : height (σ.rays i) ≠ 1 := by omega
      rw [if_neg hne]
      dsimp only [height] at h0
      rw [h0, Int.zero_mul]
    · rw [if_pos h1']
      dsimp only [height] at h1'
      rw [h1', Int.one_mul]
  rw [hcongr, h1]
  dsimp only [heightDual]
  by_cases hk : k.val = d
  · have hkeq : ⟨d, Nat.lt_succ_self d⟩ = k := Fin.ext hk.symm
    rw [if_pos hkeq, if_pos hk]
  · have hkne : ⟨d, Nat.lt_succ_self d⟩ ≠ k := fun heq => hk (congrArg Fin.val heq).symm
    rw [if_neg hkne, if_neg hk]

private theorem cone_rays_inj {d : Nat} (σ : UnimodularCone d) {i j : Fin (d + 1)}
    (heq : σ.rays i = σ.rays j) : i = j := by
  have h1 := σ.dual_rays i j
  rw [← heq, σ.dual_rays i i, if_pos rfl] at h1
  by_cases hij : i = j
  · exact hij
  · rw [if_neg hij] at h1; cases h1

private theorem cone_no_sum_ray {d : Nat} (σ : UnimodularCone d) (a b : Fin (d + 1)) (hab : a ≠ b) :
    ∀ c : Fin (d + 1), σ.rays c ≠ vecAdd (σ.rays a) (σ.rays b) := by
  intro c hc
  have ha := congrArg (dot (σ.dual a)) hc
  have hb := congrArg (dot (σ.dual b)) hc
  rw [σ.dual_rays a c, dot_add_right, σ.dual_rays a a, σ.dual_rays a b, if_pos rfl, if_neg hab] at ha
  rw [σ.dual_rays b c, dot_add_right, σ.dual_rays b a, σ.dual_rays b b, if_neg hab.symm, if_pos rfl] at hb
  by_cases hac : a = c
  · subst hac
    rw [if_neg hab.symm] at hb; omega
  · rw [if_neg hac] at ha; omega

/-- Coordinate of a vector `x` along ray `r` in cone `σ` (or `0` if `r` is not a ray of `σ`). -/
private def rayCoord {d : Nat} (σ : UnimodularCone d) (x : Vec d) (r : Vec d) : Int :=
  match findRay σ.rays r with
  | some i => dot (σ.dual i) x
  | none => 0

private theorem rayCoord_of_ray {d : Nat} (σ : UnimodularCone d) (x : Vec d) (i : Fin (d + 1)) :
    rayCoord σ x (σ.rays i) = dot (σ.dual i) x := by
  dsimp only [rayCoord]
  cases hf : findRay σ.rays (σ.rays i) with
  | none => exact absurd rfl (findRay_none σ.rays (σ.rays i) hf i)
  | some j =>
    have hji : j = i := cone_rays_inj σ (findRay_some σ.rays (σ.rays i) j hf)
    rw [hji]

private theorem rayCoord_of_not_ray {d : Nat} (σ : UnimodularCone d) (x : Vec d) (r : Vec d)
    (h : ∀ i : Fin (d + 1), σ.rays i ≠ r) : rayCoord σ x r = 0 := by
  dsimp only [rayCoord]
  cases hf : findRay σ.rays r with
  | none => rfl
  | some j => exact absurd (findRay_some σ.rays r j hf) (h j)

private theorem rayCoord_nonneg {d : Nat} (σ : UnimodularCone d) (x : Vec d) (hx : InCone d σ x)
    (r : Vec d) : 0 ≤ rayCoord σ x r := by
  dsimp only [rayCoord]
  cases findRay σ.rays r with
  | none => exact Int.le_refl 0
  | some i => exact hx i

private theorem rayCoord_eq_of_compat {d : Nat} (σ1 σ2 : UnimodularCone d) (x : Vec d)
    (hx1 : InCone d σ1 x) (hx2 : InCone d σ2 x)
    (h12 : ∀ i : Fin (d + 1), 0 < dot (σ1.dual i) x →
      ∃ j : Fin (d + 1), σ2.rays j = σ1.rays i ∧ dot (σ2.dual j) x = dot (σ1.dual i) x)
    (h21 : ∀ j : Fin (d + 1), 0 < dot (σ2.dual j) x →
      ∃ i : Fin (d + 1), σ1.rays i = σ2.rays j ∧ dot (σ1.dual i) x = dot (σ2.dual j) x) :
    ∀ r : Vec d, rayCoord σ1 x r = rayCoord σ2 x r := by
  intro r
  have hge1 := rayCoord_nonneg σ1 x hx1 r
  have hge2 := rayCoord_nonneg σ2 x hx2 r
  by_cases hp1 : 0 < rayCoord σ1 x r
  · dsimp only [rayCoord] at hp1 ⊢
    cases hf1 : findRay σ1.rays r with
    | none => rw [hf1] at hp1; dsimp only at hp1; omega
    | some i =>
      rw [hf1] at hp1
      have hri : σ1.rays i = r := findRay_some _ _ _ hf1
      rcases h12 i hp1 with ⟨j, hjr, hjc⟩
      have h2eq : rayCoord σ2 x r = dot (σ2.dual j) x := by
        rw [← hri, ← hjr]; exact rayCoord_of_ray σ2 x j
      dsimp only [rayCoord] at h2eq
      rw [h2eq, hjc]
  · by_cases hp2 : 0 < rayCoord σ2 x r
    · dsimp only [rayCoord] at hp2 ⊢
      cases hf2 : findRay σ2.rays r with
      | none => rw [hf2] at hp2; dsimp only at hp2; omega
      | some j =>
        rw [hf2] at hp2
        have hrj : σ2.rays j = r := findRay_some _ _ _ hf2
        rcases h21 j hp2 with ⟨i, hir, hic⟩
        have h1eq : rayCoord σ1 x r = dot (σ1.dual i) x := by
          rw [← hrj, ← hir]; exact rayCoord_of_ray σ1 x i
        dsimp only [rayCoord] at h1eq
        rw [h1eq, hic]
    · omega

private theorem compat_of_rayCoord_eq {d : Nat} (σ1 σ2 : UnimodularCone d) (x : Vec d)
    (heq : ∀ r : Vec d, rayCoord σ1 x r = rayCoord σ2 x r) :
    ∀ i : Fin (d + 1), 0 < dot (σ1.dual i) x →
      ∃ j : Fin (d + 1), σ2.rays j = σ1.rays i ∧ dot (σ2.dual j) x = dot (σ1.dual i) x := by
  intro i hi
  have h1 := heq (σ1.rays i)
  rw [rayCoord_of_ray σ1 x i] at h1
  dsimp only [rayCoord] at h1
  cases hf2 : findRay σ2.rays (σ1.rays i) with
  | none => rw [hf2] at h1; dsimp only at h1; omega
  | some j =>
    rw [hf2] at h1
    exact ⟨j, findRay_some _ _ _ hf2, h1.symm⟩

/-! ## Section 3: General Star Subdivision Engine -/

/-- Replace ray `a` by `rays a + rays b` in a unimodular cone (`a ≠ b`), updating the dual basis
at `b` to `dual b - dual a`. -/
private def replaceRayWithSum {d : Nat} (σ : UnimodularCone d) (a b : Fin (d + 1)) (hab : a ≠ b) :
    UnimodularCone d where
  rays := fun i => if i = a then vecAdd (σ.rays a) (σ.rays b) else σ.rays i
  dual := fun i => if i = b then vecSub (σ.dual b) (σ.dual a) else σ.dual i
  dual_rays := fun i j => by
    by_cases hib : i = b
    · subst hib
      rw [if_pos rfl]
      by_cases hja : j = a
      · subst hja
        rw [if_pos rfl, dot_sub_left, dot_add_right, dot_add_right,
            σ.dual_rays i j, σ.dual_rays i i, σ.dual_rays j j, σ.dual_rays j i,
            if_neg hab.symm, if_pos rfl, if_pos rfl, if_neg hab]
        rfl
      · rw [if_neg hja, dot_sub_left, σ.dual_rays i j, σ.dual_rays a j]
        have hne : a ≠ j := fun h => hja h.symm
        rw [if_neg hne]; omega
    · rw [if_neg hib]
      by_cases hja : j = a
      · subst hja
        rw [if_pos rfl, dot_add_right, σ.dual_rays i j, σ.dual_rays i b, if_neg hib]
        omega
      · rw [if_neg hja, σ.dual_rays i j]
  rays_dual := fun k m => by
    rw [← σ.rays_dual k m]
    apply finSum_eq_if_agree_except_two a b hab
    · intro i hia hib
      rw [if_neg hia, if_neg hib]
    · rw [if_pos rfl, if_neg hab, if_neg hab.symm, if_pos rfl]
      dsimp only [vecAdd, vecSub]
      rw [Int.add_mul, Int.mul_sub]
      omega

private def subdivideCone {d : Nat} (u w : Vec d) (σ : UnimodularCone d) : List (UnimodularCone d) :=
  match findRay σ.rays u, findRay σ.rays w with
  | some a, some b =>
    if hab : a ≠ b then
      [replaceRayWithSum σ a b hab, replaceRayWithSum σ b a hab.symm]
    else [σ]
  | _, _ => [σ]

private def subdivideFan {d : Nat} (u w : Vec d) (fan : List (UnimodularCone d)) :
    List (UnimodularCone d) :=
  fan.flatMap (subdivideCone u w)

private theorem replaceRayWithSum_semistable {d : Nat} (σ : UnimodularCone d)
    (a b : Fin (d + 1)) (hab : a ≠ b)
    (hss : ConeSemistable d σ)
    (hsum : height (vecAdd (σ.rays a) (σ.rays b)) = 1) :
    ConeSemistable d (replaceRayWithSum σ a b hab) := by
  constructor
  · intro i
    dsimp only [replaceRayWithSum]
    by_cases hia : i = a
    · subst hia; rw [if_pos rfl]; exact Or.inr hsum
    · rw [if_neg hia]; exact hss.1 i
  · refine ⟨a, ?_⟩
    dsimp only [replaceRayWithSum]
    rw [if_pos rfl]; exact hsum

private theorem subdivideCone_semistable {d : Nat} (u w : Vec d)
    (hu : height u = 1) (hw : height w = 0)
    (σ : UnimodularCone d) (hss : ConeSemistable d σ) :
    ∀ τ ∈ subdivideCone u w σ, ConeSemistable d τ := by
  dsimp only [subdivideCone]
  cases ha : findRay σ.rays u with
  | none =>
    intro τ hτ; cases hτ with
    | head _ => exact hss
    | tail _ h2 => cases h2
  | some a =>
    cases hb : findRay σ.rays w with
    | none =>
      intro τ hτ; cases hτ with
      | head _ => exact hss
      | tail _ h2 => cases h2
    | some b =>
      have hra : σ.rays a = u := findRay_some σ.rays u a ha
      have hrb : σ.rays b = w := findRay_some σ.rays w b hb
      by_cases hab : a ≠ b
      · dsimp only []
        rw [dif_pos hab]
        have hsum1 : height (vecAdd (σ.rays a) (σ.rays b)) = 1 := by
          dsimp only [height, vecAdd]; rw [hra, hrb]; dsimp only [height] at hu hw; omega
        have hsum2 : height (vecAdd (σ.rays b) (σ.rays a)) = 1 := by
          dsimp only [height, vecAdd]; rw [hra, hrb]; dsimp only [height] at hu hw; omega
        intro τ hτ
        cases hτ with
        | head _ => exact replaceRayWithSum_semistable σ a b hab hss hsum1
        | tail _ h2 =>
          cases h2 with
          | head _ => exact replaceRayWithSum_semistable σ b a hab.symm hss hsum2
          | tail _ h3 => cases h3
      · dsimp only []
        rw [dif_neg hab]
        intro τ hτ; cases hτ with
        | head _ => exact hss
        | tail _ h2 => cases h2

private theorem subdivideFan_semistable {d : Nat} (u w : Vec d)
    (hu : height u = 1) (hw : height w = 0)
    (fan : List (UnimodularCone d)) (hss : ∀ σ ∈ fan, ConeSemistable d σ) :
    ∀ τ ∈ subdivideFan u w fan, ConeSemistable d τ := by
  intro τ hτ
  rcases List.mem_flatMap.mp hτ with ⟨σ, hσ, hτσ⟩
  exact subdivideCone_semistable u w hu hw σ (hss σ hσ) τ hτσ

private theorem subdivideCone_complete {d : Nat} (u w : Vec d) (σ : UnimodularCone d)
    (x : Vec d) (hx : InCone d σ x) :
    ∃ τ ∈ subdivideCone u w σ, InCone d τ x := by
  dsimp only [subdivideCone]
  cases ha : findRay σ.rays u with
  | none => exact ⟨σ, List.Mem.head _, hx⟩
  | some a =>
    cases hb : findRay σ.rays w with
    | none => exact ⟨σ, List.Mem.head _, hx⟩
    | some b =>
      by_cases hab : a ≠ b
      · dsimp only []
        rw [dif_pos hab]
        by_cases hle : dot (σ.dual a) x ≤ dot (σ.dual b) x
        · refine ⟨replaceRayWithSum σ a b hab, List.Mem.head _, fun i => ?_⟩
          dsimp only [replaceRayWithSum]
          by_cases hib : i = b
          · subst hib; rw [if_pos rfl, dot_sub_left]; omega
          · rw [if_neg hib]; exact hx i
        · refine ⟨replaceRayWithSum σ b a hab.symm, List.Mem.tail _ (List.Mem.head _), fun i => ?_⟩
          dsimp only [replaceRayWithSum]
          by_cases hia : i = a
          · subst hia; rw [if_pos rfl, dot_sub_left]; omega
          · rw [if_neg hia]; exact hx i
      · dsimp only []; rw [dif_neg hab]; exact ⟨σ, List.Mem.head _, hx⟩

private theorem subdivideFan_complete {d : Nat} (u w : Vec d)
    (fan : List (UnimodularCone d)) (hcomp : FanComplete d fan) :
    FanComplete d (subdivideFan u w fan) := by
  intro x hx
  rcases hcomp x hx with ⟨σ, hσ, hIn⟩
  rcases subdivideCone_complete u w σ x hIn with ⟨τ, hτσ, hInτ⟩
  exact ⟨τ, List.mem_flatMap.mpr ⟨σ, hσ, hτσ⟩, hInτ⟩

private theorem replaceRayWithSum_inCone_parent {d : Nat} (σ : UnimodularCone d)
    (a b : Fin (d + 1)) (hab : a ≠ b) (x : Vec d)
    (hx : InCone d (replaceRayWithSum σ a b hab) x) :
    InCone d σ x ∧ dot (σ.dual a) x ≤ dot (σ.dual b) x := by
  have ha : 0 ≤ dot (σ.dual a) x := by
    have h := hx a; dsimp only [replaceRayWithSum] at h; rw [if_neg hab] at h; exact h
  have hb_diff : 0 ≤ dot (σ.dual b) x - dot (σ.dual a) x := by
    have h := hx b; dsimp only [replaceRayWithSum] at h; rw [if_pos rfl, dot_sub_left] at h; exact h
  refine ⟨fun i => ?_, by omega⟩
  by_cases hib : i = b
  · subst hib; omega
  · have h := hx i; dsimp only [replaceRayWithSum] at h; rw [if_neg hib] at h; exact h

/-- Exact formula for `rayCoord` on a child cone `replaceRayWithSum σ a b hab`:
depends ONLY on `rayCoord σ x` and `u = σ.rays a, w = σ.rays b`! -/
private theorem rayCoord_replaceRayWithSum {d : Nat} (σ : UnimodularCone d)
    (a b : Fin (d + 1)) (hab : a ≠ b) (x : Vec d)
    (hx : InCone d (replaceRayWithSum σ a b hab) x) (r : Vec d) :
    let u := σ.rays a
    let w := σ.rays b
    let m := min (rayCoord σ x u) (rayCoord σ x w)
    rayCoord (replaceRayWithSum σ a b hab) x r =
      if vecEqB r (vecAdd u w) then rayCoord σ x (vecAdd u w) + m
      else if vecEqB r u then rayCoord σ x u - m
      else if vecEqB r w then rayCoord σ x w - m
      else rayCoord σ x r := by
  intro u w m
  have hparent := replaceRayWithSum_inCone_parent σ a b hab x hx
  have hcu : rayCoord σ x u = dot (σ.dual a) x := rayCoord_of_ray σ x a
  have hcw : rayCoord σ x w = dot (σ.dual b) x := rayCoord_of_ray σ x b
  have hm : m = dot (σ.dual a) x := by
    dsimp only [m]; rw [hcu, hcw]; exact Int.min_eq_left hparent.2
  have hnosum : rayCoord σ x (vecAdd u w) = 0 :=
    rayCoord_of_not_ray σ x (vecAdd u w) (cone_no_sum_ray σ a b hab)
  have huw : u ≠ w := fun h => hab (cone_rays_inj σ h)
  cases h1 : vecEqB r (vecAdd u w)
  · simp only [Bool.false_eq_true, ite_false]
    cases h2 : vecEqB r u
    · simp only [Bool.false_eq_true, ite_false]
      cases h3 : vecEqB r w
      · simp only [Bool.false_eq_true, ite_false]
        have hr_sum : r ≠ vecAdd u w := fun h => by have := (vecEqB_true_iff r _).mpr h; rw [h1] at this; cases this
        have hr_u : r ≠ u := fun h => by have := (vecEqB_true_iff r _).mpr h; rw [h2] at this; cases this
        have hr_w : r ≠ w := fun h => by have := (vecEqB_true_iff r _).mpr h; rw [h3] at this; cases this
        cases hf : findRay σ.rays r with
        | none =>
          rw [rayCoord_of_not_ray σ x r (findRay_none _ _ hf)]
          apply rayCoord_of_not_ray
          intro i
          dsimp only [replaceRayWithSum]
          by_cases hia : i = a
          · rw [if_pos hia]; exact hr_sum.symm
          · rw [if_neg hia]; exact findRay_none _ _ hf i
        | some j =>
          have hjr : σ.rays j = r := findRay_some _ _ _ hf
          have hja : j ≠ a := fun h => hr_u (hjr.symm.trans (congrArg σ.rays h))
          have hjb : j ≠ b := fun h => hr_w (hjr.symm.trans (congrArg σ.rays h))
          have hray_eq : (replaceRayWithSum σ a b hab).rays j = r := by
            dsimp only [replaceRayWithSum]; rw [if_neg hja]; exact hjr
          have hL : rayCoord (replaceRayWithSum σ a b hab) x r = dot (σ.dual j) x := by
            rw [← hray_eq, rayCoord_of_ray]; dsimp only [replaceRayWithSum]; rw [if_neg hjb]
          rw [hL, ← hjr, rayCoord_of_ray]
      · simp only [ite_true]
        have hrw : r = w := (vecEqB_true_iff _ _).mp h3
        subst hrw
        have hray_b : (replaceRayWithSum σ a b hab).rays b = w := by
          dsimp only [replaceRayWithSum]; rw [if_neg hab.symm]
        have hL : rayCoord (replaceRayWithSum σ a b hab) x w = dot (σ.dual b) x - dot (σ.dual a) x := by
          rw [← hray_b, rayCoord_of_ray]; dsimp only [replaceRayWithSum]; rw [if_pos rfl, dot_sub_left]
        rw [hL, hcw, hm]
    · simp only [ite_true]
      have hru : r = u := (vecEqB_true_iff _ _).mp h2
      subst hru
      have hnot : ∀ i : Fin (d + 1), (replaceRayWithSum σ a b hab).rays i ≠ u := by
        intro i hi
        dsimp only [replaceRayWithSum] at hi
        by_cases hia : i = a
        · rw [if_pos hia] at hi
          exact cone_no_sum_ray σ a b hab a hi.symm
        · rw [if_neg hia] at hi
          exact hia (cone_rays_inj σ hi)
      rw [rayCoord_of_not_ray _ _ _ hnot, hcu, hm, Int.sub_self]
  · simp only [ite_true]
    have hrsum : r = vecAdd u w := (vecEqB_true_iff _ _).mp h1
    subst hrsum
    have hray_a : (replaceRayWithSum σ a b hab).rays a = vecAdd u w := by
      dsimp only [replaceRayWithSum]; rw [if_pos rfl]
    have hL : rayCoord (replaceRayWithSum σ a b hab) x (vecAdd u w) = dot (σ.dual a) x := by
      rw [← hray_a, rayCoord_of_ray]; dsimp only [replaceRayWithSum]; rw [if_neg hab]
    rw [hL, hnosum, hm, Int.zero_add]

/-- Universal formula for `rayCoord` after `subdivideCone u w σ` (depends ONLY on `rayCoord σ x`!):
implies `FanCompatible` is preserved by `subdivideFan u w` in a few lines! -/
private theorem rayCoord_subdivideCone {d : Nat} (u w : Vec d) (huw : u ≠ w)
    (σ τ : UnimodularCone d) (hτ : τ ∈ subdivideCone u w σ)
    (x : Vec d) (hx : InCone d τ x) :
    InCone d σ x ∧
    ∀ r : Vec d,
      let m := min (rayCoord σ x u) (rayCoord σ x w)
      rayCoord τ x r =
        if vecEqB r (vecAdd u w) then rayCoord σ x (vecAdd u w) + m
        else if vecEqB r u then rayCoord σ x u - m
        else if vecEqB r w then rayCoord σ x w - m
        else rayCoord σ x r := by
  have hunsplit : (findRay σ.rays u = none ∨ findRay σ.rays w = none) →
      InCone d σ x →
      ∀ r : Vec d,
        let m := min (rayCoord σ x u) (rayCoord σ x w)
        rayCoord σ x r =
          if vecEqB r (vecAdd u w) then rayCoord σ x (vecAdd u w) + m
          else if vecEqB r u then rayCoord σ x u - m
          else if vecEqB r w then rayCoord σ x w - m
          else rayCoord σ x r := by
    intro hnone hσx r
    have hm0 : min (rayCoord σ x u) (rayCoord σ x w) = 0 := by
      have hge_u := rayCoord_nonneg σ x hσx u
      have hge_w := rayCoord_nonneg σ x hσx w
      rcases hnone with hu_none | hw_none
      · have h0 : rayCoord σ x u = 0 := by dsimp only [rayCoord]; rw [hu_none]
        rw [h0]; exact Int.min_eq_left hge_w
      · have h0 : rayCoord σ x w = 0 := by dsimp only [rayCoord]; rw [hw_none]
        rw [h0]; exact Int.min_eq_right hge_u
    dsimp only []
    rw [hm0]
    cases h1 : vecEqB r (vecAdd u w)
    · simp only [Bool.false_eq_true, ite_false]
      cases h2 : vecEqB r u
      · simp only [Bool.false_eq_true, ite_false]
        cases h3 : vecEqB r w
        · simp only [Bool.false_eq_true, ite_false]
        · simp only [ite_true, Int.sub_zero]; rw [(vecEqB_true_iff _ _).mp h3]
      · simp only [ite_true, Int.sub_zero]; rw [(vecEqB_true_iff _ _).mp h2]
    · simp only [ite_true, Int.add_zero]; rw [(vecEqB_true_iff _ _).mp h1]
  dsimp only [subdivideCone] at hτ
  cases ha : findRay σ.rays u with
  | none =>
    rw [ha] at hτ
    cases hτ with
    | head _ => exact ⟨hx, hunsplit (Or.inl ha) hx⟩
    | tail _ h2 => cases h2
  | some a =>
    rw [ha] at hτ
    cases hb : findRay σ.rays w with
    | none =>
      rw [hb] at hτ
      cases hτ with
      | head _ => exact ⟨hx, hunsplit (Or.inr hb) hx⟩
      | tail _ h2 => cases h2
    | some b =>
      rw [hb] at hτ
      have hra : σ.rays a = u := findRay_some _ _ _ ha
      have hrb : σ.rays b = w := findRay_some _ _ _ hb
      have hab : a ≠ b := fun h => huw (hra.symm.trans (congrArg σ.rays h |>.trans hrb))
      dsimp only [] at hτ
      rw [dif_pos hab] at hτ
      cases hτ with
      | head _ =>
        refine ⟨(replaceRayWithSum_inCone_parent σ a b hab x hx).1, fun r => ?_⟩
        have h := rayCoord_replaceRayWithSum σ a b hab x hx r
        rw [hra, hrb] at h
        exact h
      | tail _ h2 =>
        cases h2 with
        | head _ =>
          refine ⟨(replaceRayWithSum_inCone_parent σ b a hab.symm x hx).1, fun r => ?_⟩
          have h := rayCoord_replaceRayWithSum σ b a hab.symm x hx r
          dsimp only [] at h ⊢
          rw [hra, hrb, vecAdd_comm w u, Int.min_comm (rayCoord σ x w) (rayCoord σ x u)] at h
          cases h1 : vecEqB r (vecAdd u w)
          · rw [h1] at h
            cases h2' : vecEqB r u
            · cases h3' : vecEqB r w
              · rw [h2', h3'] at h; exact h
              · rw [h3'] at h; exact h
            · have hrne : vecEqB r w = false := by
                cases hc : vecEqB r w
                · rfl
                · exfalso
                  exact huw (((vecEqB_true_iff _ _).mp h2').symm.trans ((vecEqB_true_iff _ _).mp hc))
              rw [hrne, h2'] at h; exact h
          · rw [h1] at h; exact h
        | tail _ h3 => cases h3

private theorem subdivideFan_compatible {d : Nat} (u w : Vec d) (huw : u ≠ w)
    (fan : List (UnimodularCone d)) (hcompat : FanCompatible d fan) :
    FanCompatible d (subdivideFan u w fan) := by
  intro τ1 hτ1 τ2 hτ2 x hx1 hx2
  rcases List.mem_flatMap.mp hτ1 with ⟨σ1, hσ1, hτσ1⟩
  rcases List.mem_flatMap.mp hτ2 with ⟨σ2, hσ2, hτσ2⟩
  rcases rayCoord_subdivideCone u w huw σ1 τ1 hτσ1 x hx1 with ⟨hIn1, hrc1⟩
  rcases rayCoord_subdivideCone u w huw σ2 τ2 hτσ2 x hx2 with ⟨hIn2, hrc2⟩
  have heq_parent : ∀ r : Vec d, rayCoord σ1 x r = rayCoord σ2 x r :=
    rayCoord_eq_of_compat σ1 σ2 x hIn1 hIn2
      (hcompat σ1 hσ1 σ2 hσ2 x hIn1 hIn2)
      (hcompat σ2 hσ2 σ1 hσ1 x hIn2 hIn1)
  apply compat_of_rayCoord_eq τ1 τ2 x
  intro r
  rw [hrc1 r, hrc2 r, heq_parent u, heq_parent w, heq_parent (vecAdd u w), heq_parent r]

private theorem subdivideFan_height1_rays {d : Nat} (u w : Vec d)
    (fan : List (UnimodularCone d)) (P : Vec d → Prop)
    (hfan : ∀ σ ∈ fan, ∀ i : Fin (d + 1), height (σ.rays i) = 1 → P (σ.rays i))
    (hnew : P (vecAdd u w)) :
    ∀ τ ∈ subdivideFan u w fan, ∀ i : Fin (d + 1), height (τ.rays i) = 1 → P (τ.rays i) := by
  intro τ hτ i hi
  rcases List.mem_flatMap.mp hτ with ⟨σ, hσ, hτσ⟩
  dsimp only [subdivideCone] at hτσ
  cases ha : findRay σ.rays u with
  | none =>
    rw [ha] at hτσ; cases hτσ with
    | head _ => exact hfan τ hσ i hi
    | tail _ h2 => cases h2
  | some a =>
    rw [ha] at hτσ
    cases hb : findRay σ.rays w with
    | none =>
      rw [hb] at hτσ; cases hτσ with
      | head _ => exact hfan τ hσ i hi
      | tail _ h2 => cases h2
    | some b =>
      rw [hb] at hτσ
      have hra : σ.rays a = u := findRay_some _ _ _ ha
      have hrb : σ.rays b = w := findRay_some _ _ _ hb
      by_cases hab : a ≠ b
      · dsimp only [] at hτσ
        rw [dif_pos hab] at hτσ
        cases hτσ with
        | head _ =>
          dsimp only [replaceRayWithSum] at hi ⊢
          by_cases hia : i = a
          · rw [if_pos hia, hra, hrb]; exact hnew
          · rw [if_neg hia] at hi ⊢; exact hfan σ hσ i hi
        | tail _ h2 =>
          cases h2 with
          | head _ =>
            dsimp only [replaceRayWithSum] at hi ⊢
            by_cases hib : i = b
            · rw [if_pos hib, hra, hrb, vecAdd_comm]; exact hnew
            · rw [if_neg hib] at hi ⊢; exact hfan σ hσ i hi
          | tail _ h3 => cases h3
      · dsimp only [] at hτσ; rw [dif_neg hab] at hτσ; cases hτσ with
        | head _ => exact hfan τ hσ i hi
        | tail _ h2 => cases h2

/-! ## Section 4: Base Fan `P^d_R` and `d`-Step Iterated Blowup Fan `compactFan d` -/

/-- Horizontal positive unit ray `r_j = (0, ..., 1, ..., 0, 0) ∈ N_d` (`h(r_j) = 0`). -/
private def rPos (d : Nat) (j : Fin d) : Vec d :=
  fun k => if k.val = j.val then 1 else 0

/-- Horizontal negative diagonal ray `r_∞ = (-1, ..., -1, 0) ∈ N_d` (`h(r_∞) = 0`). -/
private def rNeg (d : Nat) : Vec d :=
  fun k => if k.val < d then -1 else 0

private def baseConeRays (d : Nat) (idx : Fin (d + 1)) : Fin (d + 1) → Vec d :=
  fun i =>
    if h : i.val < d then
      if i = idx then rNeg d else rPos d ⟨i.val, h⟩
    else e0 d

private def baseConeDual (d : Nat) (idx : Fin (d + 1)) : Fin (d + 1) → Vec d :=
  fun i =>
    if i.val < d then
      if idx.val < d then
        if i = idx then
          fun m => if m.val = idx.val then -1 else 0
        else
          fun m => if m.val = i.val then 1 else if m.val = idx.val then -1 else 0
      else
        fun m => if m.val = i.val then 1 else 0
    else
      e0 d

private theorem baseCone_dual_rays (d : Nat) (idx i j : Fin (d + 1)) :
    dot (baseConeDual d idx i) (baseConeRays d idx j) = if i = j then 1 else 0 := by
  dsimp only [dot, baseConeDual, baseConeRays]
  by_cases hid : i.val < d
  · rw [if_pos hid]
    by_cases hidx : idx.val < d
    · rw [if_pos hidx]
      by_cases hiidx : i = idx
      · subst hiidx
        rw [if_pos rfl]
        rw [finSum_single i _ (fun k hk => by
          rw [if_neg (fun h => hk (Fin.ext h)), Int.zero_mul])]
        rw [if_pos rfl]
        by_cases hjd : j.val < d
        · rw [dif_pos hjd]
          by_cases hji : j = i
          · subst hji; rw [if_pos rfl, if_pos rfl]; dsimp only [rNeg]; rw [if_pos hid]; rfl
          · rw [if_neg hji, if_neg (fun h => hji h.symm)]
            dsimp only [rPos]; rw [if_neg (fun h => hji (Fin.ext h.symm))]; rfl
        · rw [dif_neg hjd, if_neg (fun h => by subst h; exact hjd hid)]
          dsimp only [e0]; rw [if_neg (by omega)]; rfl
      · rw [if_neg hiidx]
        rw [finSum_two i idx hiidx _ (fun k hki hkidx => by
          rw [if_neg (fun h => hki (Fin.ext h)), if_neg (fun h => hkidx (Fin.ext h)), Int.zero_mul])]
        rw [if_pos rfl, if_neg (fun h => hiidx (Fin.ext h.symm)), if_pos rfl, Int.one_mul]
        by_cases hjd : j.val < d
        · rw [dif_pos hjd]
          by_cases hjidx : j = idx
          · subst hjidx
            rw [if_pos rfl, if_neg hiidx]
            dsimp only [rNeg]; rw [if_pos hid, if_pos hidx]; rfl
          · rw [if_neg hjidx]
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl]
              dsimp only [rPos]
              rw [if_pos rfl, if_neg (fun h => hiidx (Fin.ext h.symm))]; rfl
            · rw [if_neg hij]
              dsimp only [rPos]
              rw [if_neg (fun h => hij (Fin.ext h)), if_neg (fun h => hjidx (Fin.ext h.symm))]; rfl
        · rw [dif_neg hjd, if_neg (fun h => by subst h; exact hjd hid)]
          dsimp only [e0]; rw [if_neg (by omega), if_neg (by omega)]; rfl
    · rw [if_neg hidx]
      rw [finSum_single i _ (fun k hk => by
        rw [if_neg (fun h => hk (Fin.ext h)), Int.zero_mul])]
      rw [if_pos rfl, Int.one_mul]
      by_cases hjd : j.val < d
      · rw [dif_pos hjd]
        have hjidx : j ≠ idx := fun h => hidx (h ▸ hjd)
        rw [if_neg hjidx]
        dsimp only [rPos]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg (fun h => hij (Fin.ext h)), if_neg hij]
      · rw [dif_neg hjd, if_neg (fun h => by subst h; exact hjd hid)]
        dsimp only [e0]; rw [if_neg (by omega)]
  · rw [if_neg hid]
    have hi_val : i.val = d := by omega
    have hi_eq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hi_val
    rw [finSum_single ⟨d, Nat.lt_succ_self d⟩ _ (fun k hk => by
      dsimp only [e0]; rw [if_neg (fun h => hk (Fin.ext h)), Int.zero_mul])]
    dsimp only [e0]; rw [if_pos rfl, Int.one_mul]
    by_cases hjd : j.val < d
    · have hne_ij : i ≠ j := fun h => by subst h; exact hid hjd
      rw [dif_pos hjd, if_neg hne_ij]
      by_cases hjidx : j = idx
      · rw [if_pos hjidx]; dsimp only [rNeg]; rw [if_neg (Nat.lt_irrefl d)]
      · rw [if_neg hjidx]; dsimp only [rPos]; rw [if_neg (by exact Nat.ne_of_gt hjd)]
    · have hj_eq : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by omega)
      rw [dif_neg hjd, if_pos (hi_eq.trans hj_eq.symm)]; dsimp only [e0]; rw [if_pos rfl]

private theorem baseCone_rays_dual (d : Nat) (idx k m : Fin (d + 1)) :
    finSum (fun i : Fin (d + 1) => baseConeRays d idx i k * baseConeDual d idx i m) =
      if k = m then 1 else 0 := by
  dsimp only [baseConeRays, baseConeDual]
  by_cases hkd : k.val < d
  · by_cases hidx : idx.val < d
    · by_cases hkidx : k = idx
      · subst hkidx
        rw [finSum_single k _ (fun i hi => by
          by_cases hid : i.val < d
          · rw [dif_pos hid, if_neg hi]; dsimp only [rPos]
            rw [if_neg (fun h => hi (Fin.ext h.symm)), Int.zero_mul]
          · rw [dif_neg hid]; dsimp only [e0]; rw [if_neg (by omega), Int.zero_mul])]
        rw [dif_pos hkd, if_pos rfl, if_pos hkd, if_pos hidx, if_pos rfl]
        dsimp only [rNeg]; rw [if_pos hkd]
        by_cases hkm : k = m
        · subst hkm; rw [if_pos rfl, if_pos rfl]; rfl
        · rw [if_neg (fun h => hkm (Fin.ext h.symm)), if_neg hkm]; rfl
      · rw [finSum_two k idx hkidx _ (fun i hik hiidx => by
          by_cases hid : i.val < d
          · rw [dif_pos hid, if_neg hiidx]; dsimp only [rPos]
            rw [if_neg (fun h => hik (Fin.ext h.symm)), Int.zero_mul]
          · rw [dif_neg hid]; dsimp only [e0]; rw [if_neg (by omega), Int.zero_mul])]
        rw [dif_pos hkd, if_neg hkidx, if_pos hkd, if_pos hidx, if_neg hkidx]
        rw [dif_pos hidx, if_pos rfl, if_pos hidx, if_pos hidx, if_pos rfl]
        dsimp only [rPos, rNeg]
        rw [if_pos rfl, if_pos hkd, Int.one_mul]
        by_cases hmk : m = k
        · subst hmk; rw [if_pos rfl, if_pos rfl, if_neg (fun h => hkidx (Fin.ext h))]; rfl
        · have hkm : k ≠ m := fun h => hmk h.symm
          rw [if_neg (fun h => hmk (Fin.ext h)), if_neg hkm]
          by_cases hmidx : m = idx
          · subst hmidx; rw [if_pos rfl]; rfl
          · rw [if_neg (fun h => hmidx (Fin.ext h))]; rfl
    · rw [finSum_single k _ (fun i hi => by
        by_cases hid : i.val < d
        · have hiidx : i ≠ idx := fun h => hidx (h ▸ hid)
          rw [dif_pos hid, if_neg hiidx]; dsimp only [rPos]
          rw [if_neg (fun h => hi (Fin.ext h.symm)), Int.zero_mul]
        · rw [dif_neg hid]; dsimp only [e0]; rw [if_neg (by omega), Int.zero_mul])]
      have hkidx : k ≠ idx := fun h => hidx (h ▸ hkd)
      rw [dif_pos hkd, if_neg hkidx, if_pos hkd, if_neg hidx]
      dsimp only [rPos]; rw [if_pos rfl, Int.one_mul]
      by_cases hkm : k = m
      · subst hkm; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (fun h => hkm (Fin.ext h.symm)), if_neg hkm]
  · have hk_val : k.val = d := by omega
    have hk_eq : k = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hk_val
    rw [finSum_single ⟨d, Nat.lt_succ_self d⟩ _ (fun i hi => by
      have hid : i.val < d := by omega
      rw [dif_pos hid]
      by_cases hiidx : i = idx
      · rw [if_pos hiidx]; dsimp only [rNeg]; rw [if_neg hkd, Int.zero_mul]
      · rw [if_neg hiidx]; dsimp only [rPos]; rw [if_neg (by omega), Int.zero_mul])]
    rw [dif_neg (Nat.lt_irrefl d), if_neg (Nat.lt_irrefl d)]
    dsimp only [e0]
    rw [if_pos (congrArg Fin.val hk_eq), Int.one_mul]
    by_cases hkm : k = m
    · subst hkm; rw [if_pos rfl, if_pos (congrArg Fin.val hk_eq)]
    · rw [if_neg hkm, if_neg (fun h => hkm (hk_eq.trans (Fin.ext h.symm)))]

private def baseCone (d : Nat) (idx : Fin (d + 1)) : UnimodularCone d where
  rays := baseConeRays d idx
  dual := baseConeDual d idx
  dual_rays := baseCone_dual_rays d idx
  rays_dual := baseCone_rays_dual d idx

private def baseFan (d : Nat) : List (UnimodularCone d) :=
  (List.finRange (d + 1)).map (baseCone d)

/-- Unified coordinate formula for `baseCone d idx`:
with `val x j := if j.val < d then x j else 0`,
`dot (baseConeDual d idx i) x = if i.val < d then val x i - val x idx else height x`
for `i ≠ idx`, and `-val x idx` for `i = idx` (when `idx.val < d`). -/
private def baseCoordVal {d : Nat} (x : Vec d) (j : Fin (d + 1)) : Int :=
  if j.val < d then x j else 0

private theorem baseCone_dot (d : Nat) (idx : Fin (d + 1)) (x : Vec d) (i : Fin (d + 1)) :
    dot ((baseCone d idx).dual i) x =
      if i.val < d then
        if i = idx then -baseCoordVal x idx
        else baseCoordVal x i - baseCoordVal x idx
      else height x := by
  dsimp only [baseCone, dot, baseConeDual, baseCoordVal]
  by_cases hid : i.val < d
  · rw [if_pos hid, if_pos hid]
    by_cases hidx : idx.val < d
    · rw [if_pos hidx, if_pos hidx]
      by_cases hiidx : i = idx
      · subst hiidx
        rw [if_pos rfl, if_pos rfl]
        rw [finSum_single i _ (fun k hk => by
          rw [if_neg (fun h => hk (Fin.ext h)), Int.zero_mul])]
        rw [if_pos rfl]; omega
      · rw [if_neg hiidx, if_neg hiidx]
        rw [finSum_two i idx hiidx _ (fun k hki hkidx => by
          rw [if_neg (fun h => hki (Fin.ext h)), if_neg (fun h => hkidx (Fin.ext h)), Int.zero_mul])]
        rw [if_pos rfl, if_neg (fun h => hiidx (Fin.ext h.symm)), if_pos rfl]
        omega
    · rw [if_neg hidx, if_neg hidx]
      have hiidx : i ≠ idx := fun h => hidx (h ▸ hid)
      rw [if_neg hiidx]
      rw [finSum_single i _ (fun k hk => by
        rw [if_neg (fun h => hk (Fin.ext h)), Int.zero_mul])]
      rw [if_pos rfl]; omega
  · rw [if_neg hid, if_neg hid]
    rw [finSum_single ⟨d, Nat.lt_succ_self d⟩ _ (fun k hk => by
      dsimp only [e0]; rw [if_neg (fun h => hk (Fin.ext h)), Int.zero_mul])]
    dsimp only [e0, height]; rw [if_pos rfl, Int.one_mul]

private theorem baseCone_inCone_iff (d : Nat) (idx : Fin (d + 1)) (x : Vec d) :
    InCone d (baseCone d idx) x ↔
      0 ≤ height x ∧ ∀ j : Fin (d + 1), baseCoordVal x idx ≤ baseCoordVal x j := by
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · have hd := h ⟨d, Nat.lt_succ_self d⟩
      rw [baseCone_dot] at hd
      rw [if_neg (Nat.lt_irrefl d)] at hd
      exact hd
    · by_cases hjd : j.val < d
      · by_cases hjidx : j = idx
        · subst hjidx; exact Int.le_refl _
        · have hj := h j
          rw [baseCone_dot, if_pos hjd, if_neg hjidx] at hj
          omega
      · have hvalj : baseCoordVal x j = 0 := by dsimp only [baseCoordVal]; rw [if_neg hjd]
        rw [hvalj]
        by_cases hidx : idx.val < d
        · have hi := h idx
          rw [baseCone_dot, if_pos hidx, if_pos rfl] at hi
          omega
        · dsimp only [baseCoordVal]; rw [if_neg hidx]; exact Int.le_refl 0
  · rintro ⟨hh, hmin⟩ i
    rw [baseCone_dot]
    by_cases hid : i.val < d
    · rw [if_pos hid]
      by_cases hiidx : i = idx
      · rw [if_pos hiidx]
        have h0 := hmin ⟨d, Nat.lt_succ_self d⟩
        have hval_d : baseCoordVal x ⟨d, Nat.lt_succ_self d⟩ = 0 := by
          dsimp only [baseCoordVal]; rw [if_neg (Nat.lt_irrefl d)]
        rw [hval_d] at h0
        omega
      · rw [if_neg hiidx]
        have hi := hmin i
        omega
    · rw [if_neg hid]; exact hh

private def findMinIdx {n : Nat} (f : Fin (n + 1) → Int) : ∀ k : Nat, k ≤ n → Fin (n + 1)
  | 0, hk => ⟨0, Nat.lt_succ_of_le hk⟩
  | m + 1, hm =>
    let best := findMinIdx f m (Nat.le_of_lt hm)
    if f ⟨m + 1, Nat.lt_succ_of_le hm⟩ ≤ f best then ⟨m + 1, Nat.lt_succ_of_le hm⟩ else best

private theorem findMinIdx_le {n : Nat} (f : Fin (n + 1) → Int) :
    ∀ (k : Nat) (hk : k ≤ n) (j : Fin (n + 1)), j.val ≤ k → f (findMinIdx f k hk) ≤ f j
  | 0, hk, j, hj => by
    dsimp only [findMinIdx]
    have hj0 : j = ⟨0, Nat.lt_succ_of_le hk⟩ := Fin.ext (by dsimp; omega)
    rw [hj0]; exact Int.le_refl _
  | m + 1, hm, j, hj => by
    dsimp only [findMinIdx]
    by_cases hle : f ⟨m + 1, Nat.lt_succ_of_le hm⟩ ≤ f (findMinIdx f m (Nat.le_of_lt hm))
    · rw [if_pos hle]
      by_cases hjm : j.val = m + 1
      · have hjeq : j = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext hjm
        rw [hjeq]; exact Int.le_refl _
      · exact Int.le_trans hle (findMinIdx_le f m (Nat.le_of_lt hm) j (by omega))
    · rw [if_neg hle]
      by_cases hjm : j.val = m + 1
      · have hjeq : j = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext hjm
        rw [hjeq]; omega
      · exact findMinIdx_le f m (Nat.le_of_lt hm) j (by omega)

private theorem baseFan_semistable (d : Nat) : ∀ σ ∈ baseFan d, ConeSemistable d σ := by
  intro σ hσ
  rcases List.mem_map.mp hσ with ⟨idx, _, rfl⟩
  constructor
  · intro i
    dsimp only [baseCone, baseConeRays]
    by_cases hid : i.val < d
    · rw [dif_pos hid]
      by_cases hiidx : i = idx
      · rw [if_pos hiidx]; left; dsimp only [height, rNeg]; rw [if_neg (Nat.lt_irrefl d)]
      · rw [if_neg hiidx]; left; dsimp only [height, rPos]; rw [if_neg (by omega)]
    · rw [dif_neg hid]; right; dsimp only [height, e0]; rw [if_pos rfl]
  · refine ⟨⟨d, Nat.lt_succ_self d⟩, ?_⟩
    dsimp only [baseCone, baseConeRays, height]
    rw [dif_neg (Nat.lt_irrefl d)]
    dsimp only [e0]; rw [if_pos rfl]

private theorem baseFan_complete (d : Nat) : FanComplete d (baseFan d) := by
  intro x hx
  let idx := findMinIdx (baseCoordVal x) d (Nat.le_refl d)
  refine ⟨baseCone d idx, List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩, ?_⟩
  rw [baseCone_inCone_iff]
  exact ⟨hx, fun j => findMinIdx_le (baseCoordVal x) d (Nat.le_refl d) j (Nat.le_of_lt_succ j.isLt)⟩

private theorem baseFan_compatible (d : Nat) : FanCompatible d (baseFan d) := by
  intro σ1 hσ1 σ2 hσ2 x hx1 hx2 i hi
  rcases List.mem_map.mp hσ1 with ⟨idx1, _, rfl⟩
  rcases List.mem_map.mp hσ2 with ⟨idx2, _, rfl⟩
  have h1 := (baseCone_inCone_iff d idx1 x).mp hx1
  have h2 := (baseCone_inCone_iff d idx2 x).mp hx2
  have hval_eq : baseCoordVal x idx1 = baseCoordVal x idx2 :=
    Int.le_antisymm (h1.2 idx2) (h2.2 idx1)
  rw [baseCone_dot] at hi
  by_cases hid : i.val < d
  · rw [if_pos hid] at hi
    by_cases hi1 : i = idx1
    · subst hi1
      rw [if_pos rfl] at hi
      -- Here `-baseCoordVal x idx1 > 0`, so `baseCoordVal x idx2 < 0`, hence `idx2.val < d`!
      have hidx2_lt : idx2.val < d := by
        by_cases hlt : idx2.val < d
        · exact hlt
        · exfalso
          have h0 : baseCoordVal x idx2 = 0 := by dsimp only [baseCoordVal]; rw [if_neg hlt]
          omega
      refine ⟨idx2, ?_, ?_⟩
      · dsimp only [baseCone, baseConeRays]
        rw [dif_pos hidx2_lt, if_pos rfl, dif_pos hid, if_pos rfl]
      · rw [baseCone_dot, if_pos hidx2_lt, if_pos rfl, baseCone_dot, if_pos hid, if_pos rfl, hval_eq]
    · rw [if_neg hi1] at hi
      -- Here `baseCoordVal x i > baseCoordVal x idx1 = baseCoordVal x idx2`, so `i ≠ idx2`!
      have hi2 : i ≠ idx2 := fun h => by rw [h, hval_eq] at hi; omega
      refine ⟨i, ?_, ?_⟩
      · dsimp only [baseCone, baseConeRays]
        rw [dif_pos hid, if_neg hi2, dif_pos hid, if_neg hi1]
      · rw [baseCone_dot, if_pos hid, if_neg hi2, baseCone_dot, if_pos hid, if_neg hi1, hval_eq]
  · refine ⟨i, ?_, ?_⟩
    · dsimp only [baseCone, baseConeRays]; rw [dif_neg hid, dif_neg hid]
    · rw [baseCone_dot, if_neg hid, baseCone_dot, if_neg hid]

/-- Iterated `k`-step star subdivision of `baseFan d` along `(e_0, r_0), ..., (e_0, r_{k-1})`. -/
private def iterSubdivide (d : Nat) : Nat → List (UnimodularCone d)
  | 0 => baseFan d
  | k + 1 =>
    if h : k < d then
      subdivideFan (e0 d) (rPos d ⟨k, h⟩) (iterSubdivide d k)
    else
      iterSubdivide d k

private def compactFan (d : Nat) : List (UnimodularCone d) :=
  iterSubdivide d d

private theorem e0_height (d : Nat) : height (e0 d) = 1 := by
  dsimp only [height, e0]; rw [if_pos rfl]

private theorem rPos_height (d : Nat) (j : Fin d) : height (rPos d j) = 0 := by
  dsimp only [height, rPos]; rw [if_neg (by omega)]

private theorem e0_ne_rPos (d : Nat) (j : Fin d) : e0 d ≠ rPos d j := by
  intro h
  have hh := congrArg height h
  rw [e0_height, rPos_height] at hh
  cases hh

private theorem vecAdd_e0_rPos (d : Nat) (j : Fin d) : vecAdd (e0 d) (rPos d j) = ePos d j := by
  funext k
  dsimp only [vecAdd, e0, rPos, ePos]
  omega

private theorem iterSubdivide_invariants (d : Nat) : ∀ k : Nat,
    (∀ σ ∈ iterSubdivide d k, ConeSemistable d σ) ∧
    FanComplete d (iterSubdivide d k) ∧
    FanCompatible d (iterSubdivide d k)
  | 0 => ⟨baseFan_semistable d, baseFan_complete d, baseFan_compatible d⟩
  | k + 1 => by
    rcases iterSubdivide_invariants d k with ⟨hss, hcomp, hcompat⟩
    dsimp only [iterSubdivide]
    by_cases hk : k < d
    · rw [dif_pos hk]
      exact ⟨subdivideFan_semistable _ _ (e0_height d) (rPos_height d ⟨k, hk⟩) _ hss,
             subdivideFan_complete _ _ _ hcomp,
             subdivideFan_compatible _ _ (e0_ne_rPos d ⟨k, hk⟩) _ hcompat⟩
    · rw [dif_neg hk]
      exact ⟨hss, hcomp, hcompat⟩

/-- The `k`-step rays approaching `standardURays d`: indices `< k` have `ePos`, indices in `[k, d)`
have `rPos`, and index `d` has `e0`. -/
private def partialURays (d k : Nat) : Fin (d + 1) → Vec d :=
  fun i =>
    if h : i.val < d then
      if i.val < k then ePos d ⟨i.val, h⟩ else rPos d ⟨i.val, h⟩
    else e0 d

private theorem iterSubdivide_has_partialU (d : Nat) :
    ∀ k : Nat, k ≤ d → ∃ σ ∈ iterSubdivide d k, σ.rays = partialURays d k
  | 0, _ => by
    refine ⟨baseCone d ⟨d, Nat.lt_succ_self d⟩,
            List.mem_map.mpr ⟨⟨d, Nat.lt_succ_self d⟩, List.mem_finRange _, rfl⟩, ?_⟩
    funext i
    dsimp only [baseCone, baseConeRays, partialURays]
    by_cases hid : i.val < d
    · rw [dif_pos hid, dif_pos hid, if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), if_neg (Nat.not_lt_zero _)]
    · rw [dif_neg hid, dif_neg hid]
  | k + 1, hk => by
    have hkd : k < d := hk
    rcases iterSubdivide_has_partialU d k (Nat.le_of_lt hkd) with ⟨σ, hσ, hσrays⟩
    dsimp only [iterSubdivide]
    rw [dif_pos hkd]
    let a : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
    let b : Fin (d + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [a, b] at this; omega
    have hra : σ.rays a = e0 d := by
      rw [hσrays]; dsimp only [partialURays, a]; rw [dif_neg (Nat.lt_irrefl d)]
    have hrb : σ.rays b = rPos d ⟨k, hkd⟩ := by
      rw [hσrays]; dsimp only [partialURays, b]; rw [dif_pos hkd, if_neg (Nat.lt_irrefl k)]
    have hfa : findRay σ.rays (e0 d) = some a := by
      cases hf : findRay σ.rays (e0 d) with
      | none => exact absurd hra (findRay_none _ _ hf a)
      | some a' =>
        have ha' : a' = a := cone_rays_inj σ ((findRay_some _ _ _ hf).trans hra.symm)
        rw [ha']
    have hfb : findRay σ.rays (rPos d ⟨k, hk⟩) = some b := by
      cases hf : findRay σ.rays (rPos d ⟨k, hk⟩) with
      | none => exact absurd hrb (findRay_none _ _ hf b)
      | some b' =>
        have hb' : b' = b := cone_rays_inj σ ((findRay_some _ _ _ hf).trans hrb.symm)
        rw [hb']
    refine ⟨replaceRayWithSum σ b a hab.symm, ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨σ, hσ, ?_⟩
      dsimp only [subdivideCone]
      rw [hfa, hfb]; dsimp only []; rw [dif_pos hab]
      exact List.Mem.tail _ (List.Mem.head _)
    · funext i
      dsimp only [replaceRayWithSum]
      by_cases hib : i = b
      · subst hib
        rw [if_pos rfl, hrb, hra, vecAdd_comm, vecAdd_e0_rPos]
        dsimp only [partialURays, b]
        rw [dif_pos hkd, if_pos (Nat.lt_succ_self k)]
      · rw [if_neg hib, hσrays]
        dsimp only [partialURays]
        by_cases hid : i.val < d
        · rw [dif_pos hid, dif_pos hid]
          have hne : i.val ≠ k := fun h => hib (Fin.ext h)
          by_cases hik : i.val < k
          · rw [if_pos hik, if_pos (Nat.lt_succ_of_lt hik)]
          · rw [if_neg hik, if_neg (by omega)]
        · rw [dif_neg hid, dif_neg hid]

private theorem part2_general_compactification (d : Nat) (_hd : 1 ≤ d) :
    ∃ fan : List (UnimodularCone d),
      (∀ σ ∈ fan, ConeSemistable d σ) ∧
      (∀ σ ∈ fan, ChartEqIsSNC d σ) ∧
      FanComplete d fan ∧
      FanCompatible d fan ∧
      (∃ σ ∈ fan, σ.rays = standardURays d) := by
  rcases iterSubdivide_invariants d d with ⟨hss, hcomp, hcompat⟩
  rcases iterSubdivide_has_partialU d d (Nat.le_refl d) with ⟨σ0, hσ0, hσ0rays⟩
  have hstd : partialURays d d = standardURays d := by
    funext i
    dsimp only [partialURays, standardURays]
    by_cases hid : i.val < d
    · rw [dif_pos hid, dif_pos hid, if_pos hid]
    · rw [dif_neg hid, dif_neg hid]
  exact ⟨compactFan d, hss, fun σ hσ => cone_chartEqIsSNC σ (hss σ hσ),
         hcomp, hcompat, ⟨σ0, hσ0, hσ0rays.trans hstd⟩⟩

/-! ## Section 5: Part 3 — Explicit 7-Cone Compactification for `d = 2` (`Z_p[x, y, z]/(x*y*z - p)`) -/

private theorem compactFan2_length : (compactFan 2).length = 7 := by
  decide

private theorem compactFan2_height1_rays :
    ∀ σ ∈ compactFan 2, ∀ i : Fin 3, height (σ.rays i) = 1 →
      σ.rays i = e0 2 ∨
      σ.rays i = ePos 2 ⟨0, by decide⟩ ∨
      σ.rays i = ePos 2 ⟨1, by decide⟩ := by
  let P : Vec 2 → Prop := fun v =>
    v = e0 2 ∨ v = ePos 2 ⟨0, by decide⟩ ∨ v = ePos 2 ⟨1, by decide⟩
  have h0 : ∀ σ ∈ iterSubdivide 2 0, ∀ i : Fin 3, height (σ.rays i) = 1 → P (σ.rays i) := by
    intro σ hσ i hi
    rcases List.mem_map.mp hσ with ⟨idx, _, rfl⟩
    dsimp only [baseCone, baseConeRays] at hi ⊢
    by_cases hid : i.val < 2
    · rw [dif_pos hid] at hi
      by_cases hiidx : i = idx
      · rw [if_pos hiidx] at hi; dsimp only [height, rNeg] at hi; rw [if_neg (by decide)] at hi; cases hi
      · rw [if_neg hiidx] at hi; dsimp only [height, rPos] at hi; rw [if_neg (by omega)] at hi; cases hi
    · rw [dif_neg hid]; exact Or.inl rfl
  have h1 : ∀ σ ∈ iterSubdivide 2 1, ∀ i : Fin 3, height (σ.rays i) = 1 → P (σ.rays i) := by
    dsimp only [iterSubdivide]
    rw [dif_pos (by decide : 0 < 2)]
    apply subdivideFan_height1_rays _ _ _ P h0
    rw [vecAdd_e0_rPos]; exact Or.inr (Or.inl rfl)
  dsimp only [compactFan, iterSubdivide]
  rw [dif_pos (by decide : 1 < 2)]
  apply subdivideFan_height1_rays _ _ _ P h1
  rw [vecAdd_e0_rPos]; exact Or.inr (Or.inr rfl)

private theorem part3_dim2_compactification :
    ∃ fan2 : List (UnimodularCone 2),
      fan2.length = 7 ∧
      (∀ σ ∈ fan2, ConeSemistable 2 σ) ∧
      (∀ σ ∈ fan2, ChartEqIsSNC 2 σ) ∧
      FanComplete 2 fan2 ∧
      FanCompatible 2 fan2 ∧
      (∃ σ ∈ fan2, σ.rays = standardURays 2) ∧
      (∀ σ ∈ fan2, ∀ i : Fin 3, height (σ.rays i) = 1 →
        σ.rays i = e0 2 ∨
        σ.rays i = ePos 2 ⟨0, by decide⟩ ∨
        σ.rays i = ePos 2 ⟨1, by decide⟩) ∧
      (∀ σ ∈ fan2, (∀ i : Fin 3, height (σ.rays i) = 1) →
        ∀ i : Fin 3, ∃ j : Fin 3, σ.rays i = standardURays 2 j) := by
  rcases iterSubdivide_invariants 2 2 with ⟨hss, hcomp, hcompat⟩
  rcases iterSubdivide_has_partialU 2 2 (Nat.le_refl 2) with ⟨σ0, hσ0, hσ0rays⟩
  have hstd : partialURays 2 2 = standardURays 2 := by
    funext i
    dsimp only [partialURays, standardURays]
    by_cases hid : i.val < 2
    · rw [dif_pos hid, dif_pos hid, if_pos hid]
    · rw [dif_neg hid, dif_neg hid]
  refine ⟨compactFan 2, compactFan2_length, hss,
          fun σ hσ => cone_chartEqIsSNC σ (hss σ hσ),
          hcomp, hcompat, ⟨σ0, hσ0, hσ0rays.trans hstd⟩,
          compactFan2_height1_rays, ?_⟩
  intro σ hσ hall i
  rcases compactFan2_height1_rays σ hσ i (hall i) with h0 | h1 | h2
  · exact ⟨⟨2, by decide⟩, h0⟩
  · exact ⟨⟨0, by decide⟩, h1⟩
  · exact ⟨⟨1, by decide⟩, h2⟩

theorem OMA.solution : type_of% @OMA.S_mo_261656.main :=
  ⟨part1_naive_homog,
   part2_general_compactification,
   part3_dim2_compactification⟩
