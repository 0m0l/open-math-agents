import OMAStatements.S_mo_394645

/-!
# Proof of MathOverflow 394645

Purely constructive proof (`[propext, Quot.sound]`, zero `Classical.choice`) of all five
parts of `OMA.S_mo_394645.main`.
-/

namespace OMA.P_mo_394645

open OMA.S_mo_394645

/-! ### Section 1: Basic Arithmetic & Sum Lemmas -/

section Basic

private theorem iSum_congr {N : Nat} {f g : Nat → Int}
    (h : ∀ k, k < N → f k = g k) : iSum N f = iSum N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [iSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem iSum_zero (N : Nat) : iSum N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => dsimp only [iSum]; rw [ih]; rfl

private theorem iSum_add (N : Nat) (f g : Nat → Int) :
    iSum N (fun k => f k + g k) = iSum N f + iSum N g := by
  induction N with
  | zero => rfl
  | succ n ih => dsimp only [iSum]; rw [ih]; omega

private theorem iSum_mul_left (N : Nat) (c : Int) (f : Nat → Int) :
    c * iSum N f = iSum N (fun k => c * f k) := by
  induction N with
  | zero => exact Int.mul_zero c
  | succ n ih => dsimp only [iSum]; rw [Int.mul_add, ih]

private theorem iSum_swap (M N : Nat) (f : Nat → Nat → Int) :
    iSum M (fun i => iSum N (fun j => f i j)) =
    iSum N (fun j => iSum M (fun i => f i j)) := by
  induction M with
  | zero => dsimp only [iSum]; exact (iSum_zero N).symm
  | succ m ih =>
    dsimp only [iSum]
    rw [ih, ← iSum_add]

private theorem iSum_nonneg {N : Nat} {f : Nat → Int}
    (h : ∀ k, k < N → 0 ≤ f k) : 0 ≤ iSum N f := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    dsimp only [iSum]
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    omega

private theorem iSum_eq_zero_iff {N : Nat} {f : Nat → Int}
    (h : ∀ k, k < N → 0 ≤ f k) :
    iSum N f = 0 ↔ ∀ k, k < N → f k = 0 := by
  induction N with
  | zero => exact ⟨fun _ _ hk => False.elim (Nat.not_lt_zero _ hk), fun _ => rfl⟩
  | succ n ih =>
    dsimp only [iSum]
    have hprev := iSum_nonneg (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hlast := h n (Nat.lt_succ_self n)
    constructor
    · intro hsum k hk
      have h1 : iSum n f = 0 := by omega
      have h2 : f n = 0 := by omega
      by_cases hkn : k < n
      · exact (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))).mp h1 k hkn
      · have heq : k = n := by omega
        subst heq; exact h2
    · intro hall
      have h1 : iSum n f = 0 :=
        (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))).mpr (fun j hj => hall j (Nat.lt_succ_of_lt hj))
      rw [h1, hall n (Nat.lt_succ_self n)]; rfl

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat m => exact Int.natCast_nonneg (m * m)
  | negSucc m =>
    have : Int.negSucc m * Int.negSucc m = Int.ofNat ((m + 1) * (m + 1)) := by
      rw [Int.negSucc_eq, Int.neg_mul_neg]; rfl
    rw [this]; exact Int.natCast_nonneg _

private theorem sq_eq_zero_int {x : Int} (h : x * x = 0) : x = 0 := by
  cases x with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ k =>
      have : Int.ofNat (k + 1) * Int.ofNat (k + 1) = Int.ofNat ((k + 1) * (k + 1)) := rfl
      rw [this] at h
      have hnat : (k + 1) * (k + 1) = 0 := Int.ofNat.inj h
      have hpos : 0 < (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
      omega
  | negSucc m =>
    have : Int.negSucc m * Int.negSucc m = Int.ofNat ((m + 1) * (m + 1)) := by
      rw [Int.negSucc_eq, Int.neg_mul_neg]; rfl
    rw [this] at h
    have hnat : (m + 1) * (m + 1) = 0 := Int.ofNat.inj h
    have hpos : 0 < (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
    omega

private theorem ziAdd_zero (z : Int × Int) : ziAdd z ziZero = z := by
  cases z; dsimp only [ziAdd, ziZero]; exact Prod.ext (by omega) (by omega)

private theorem ziZero_add (z : Int × Int) : ziAdd ziZero z = z := by
  cases z; dsimp only [ziAdd, ziZero]; exact Prod.ext (by omega) (by omega)

private theorem ziSmul_zero (c : Int) : ziSmul c ziZero = ziZero := by
  dsimp only [ziSmul, ziZero]; exact Prod.ext (Int.mul_zero c) (Int.mul_zero c)

private theorem ziZero_smul (z : Int × Int) : ziSmul 0 z = ziZero := by
  cases z; dsimp only [ziSmul, ziZero]; exact Prod.ext (Int.zero_mul _) (Int.zero_mul _)

private theorem ziSmul_smul (a b : Int) (z : Int × Int) :
    ziSmul a (ziSmul b z) = ziSmul (a * b) z := by
  cases z; dsimp only [ziSmul]; exact Prod.ext (Int.mul_assoc a b _).symm (Int.mul_assoc a b _).symm

private theorem ziSmul_add (c : Int) (z w : Int × Int) :
    ziSmul c (ziAdd z w) = ziAdd (ziSmul c z) (ziSmul c w) := by
  cases z; cases w; dsimp only [ziSmul, ziAdd]
  exact Prod.ext (Int.mul_add c _ _) (Int.mul_add c _ _)

private theorem ziSum_congr {N : Nat} {f g : Nat → Int × Int}
    (h : ∀ k, k < N → f k = g k) : ziSum N f = ziSum N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [ziSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem ziSum_zero (N : Nat) : ziSum N (fun _ => ziZero) = ziZero := by
  induction N with
  | zero => rfl
  | succ n ih => dsimp only [ziSum]; rw [ih, ziAdd_zero]

private theorem ziSum_single {N j : Nat} (hj : j < N) (f : Nat → Int × Int) :
    ziSum N (fun k => if k = j then f k else ziZero) = f j := by
  induction N with
  | zero => omega
  | succ n ih =>
    dsimp only [ziSum]
    by_cases hnj : n = j
    · subst hnj
      rw [if_pos rfl]
      rw [ziSum_congr (g := fun _ => ziZero) (fun k hk => if_neg (by omega)), ziSum_zero, ziZero_add]
    · rw [if_neg hnj, ih (by omega), ziAdd_zero]

private theorem ziSum_fst (N : Nat) (f : Nat → Int × Int) :
    (ziSum N f).1 = iSum N (fun k => (f k).1) := by
  induction N with
  | zero => rfl
  | succ n ih => dsimp only [ziSum, ziAdd, iSum]; rw [ih]

private theorem ziSum_snd (N : Nat) (f : Nat → Int × Int) :
    (ziSum N f).2 = iSum N (fun k => (f k).2) := by
  induction N with
  | zero => rfl
  | succ n ih => dsimp only [ziSum, ziAdd, iSum]; rw [ih]

private theorem ziSmul_eq_zero_of_ne {c : Int} {z : Int × Int}
    (hc : c ≠ 0) (hz : ziSmul c z = ziZero) : z = ziZero := by
  cases z with | mk a b =>
  dsimp only [ziSmul, ziZero] at hz
  have h1 : c * a = 0 := congrArg Prod.fst hz
  have h2 : c * b = 0 := congrArg Prod.snd hz
  have ha : a = 0 := (Int.mul_eq_zero.mp h1).resolve_left hc
  have hb : b = 0 := (Int.mul_eq_zero.mp h2).resolve_left hc
  exact Prod.ext ha hb

end Basic

/-! ### Section 2: Part 1 — General Hermitian Bicomplexes & 5-Dim `∂∂̄`-Metric Counterexample -/

section Part1

private theorem vecInner_symm (N : Nat) (u v : Nat → Int × Int) :
    vecInner N u v = vecInner N v u := by
  dsimp only [vecInner]
  apply iSum_congr; intro k _
  rw [Int.mul_comm (u k).1 (v k).1, Int.mul_comm (u k).2 (v k).2]

private theorem vecInner_add_left (N : Nat) (u v w : Nat → Int × Int) :
    vecInner N (vecAdd u v) w = vecInner N u w + vecInner N v w := by
  dsimp only [vecInner, vecAdd, ziAdd]
  rw [← iSum_add]
  apply iSum_congr; intro k _
  rw [Int.add_mul, Int.add_mul]; omega

private theorem vecInner_add_right (N : Nat) (u v w : Nat → Int × Int) :
    vecInner N u (vecAdd v w) = vecInner N u v + vecInner N u w := by
  rw [vecInner_symm, vecInner_add_left, vecInner_symm N v u, vecInner_symm N w u]

private theorem vecInner_nonneg (N : Nat) (u : Nat → Int × Int) :
    0 ≤ vecInner N u u := by
  dsimp only [vecInner]
  exact iSum_nonneg (fun k _ => Int.add_nonneg (sq_nonneg_int (u k).1) (sq_nonneg_int (u k).2))

private theorem vecInner_zero_left {N : Nat} {u v : Nat → Int × Int}
    (hu : IsZeroVec N u) : vecInner N u v = 0 := by
  dsimp only [vecInner]
  rw [iSum_congr (g := fun _ => 0) (fun k hk => by rw [hu k hk]; simp [ziZero]), iSum_zero]

private theorem vecInner_zero_right {N : Nat} {u v : Nat → Int × Int}
    (hv : IsZeroVec N v) : vecInner N u v = 0 := by
  rw [vecInner_symm]; exact vecInner_zero_left hv

private theorem vecInner_self_eq_zero_iff (N : Nat) (u : Nat → Int × Int) :
    vecInner N u u = 0 ↔ IsZeroVec N u := by
  constructor
  · intro h0 k hk
    dsimp only [vecInner] at h0
    have hall := (iSum_eq_zero_iff (fun j _ =>
      Int.add_nonneg (sq_nonneg_int (u j).1) (sq_nonneg_int (u j).2))).mp h0 k hk
    have h1 := sq_nonneg_int (u k).1
    have h2 := sq_nonneg_int (u k).2
    have hz1 : (u k).1 = 0 := sq_eq_zero_int (by omega)
    have hz2 : (u k).2 = 0 := sq_eq_zero_int (by omega)
    cases huk : u k; rw [huk] at hz1 hz2; dsimp only at hz1 hz2
    exact Prod.ext hz1 hz2
  · intro hu; exact vecInner_zero_left hu

private theorem part1_laplacian_iff (N : Nat) (D Ds : (Nat → Int × Int) → (Nat → Int × Int))
    (hadj : IsFormalAdjoint N D Ds) (u : Nat → Int × Int) :
    IsZeroVec N (laplacian D Ds u) ↔ IsZeroVec N (D u) ∧ IsZeroVec N (Ds u) := by
  constructor
  · intro hlap
    have h0 : vecInner N (laplacian D Ds u) u = 0 := vecInner_zero_left hlap
    have hexp : vecInner N (laplacian D Ds u) u =
        vecInner N (Ds u) (Ds u) + vecInner N (D u) (D u) := by
      change vecInner N (vecAdd (D (Ds u)) (Ds (D u))) u = _
      rw [vecInner_add_left, hadj (Ds u) u, vecInner_symm N (Ds (D u)) u, ← hadj u (D u)]
    have h1 := vecInner_nonneg N (Ds u)
    have h2 := vecInner_nonneg N (D u)
    have hDu : vecInner N (D u) (D u) = 0 := by omega
    have hDsu : vecInner N (Ds u) (Ds u) = 0 := by omega
    exact ⟨(vecInner_self_eq_zero_iff N (D u)).mp hDu,
           (vecInner_self_eq_zero_iff N (Ds u)).mp hDsu⟩
  · rintro ⟨hDu, hDsu⟩
    have h1 : IsZeroVec N (D (Ds u)) := by
      apply (vecInner_self_eq_zero_iff N (D (Ds u))).mp
      rw [hadj (Ds u) (D (Ds u))]
      exact vecInner_zero_left hDsu
    have h2 : IsZeroVec N (Ds (D u)) := by
      apply (vecInner_self_eq_zero_iff N (Ds (D u))).mp
      rw [← hadj (Ds (D u)) (D u)]
      exact vecInner_zero_right hDu
    intro k hk
    dsimp only [laplacian, vecAdd]
    rw [h1 k hk, h2 k hk]; rfl

private theorem part1_kahler_identity (N : Nat)
    (Del DelS Dbar DbarS : (Nat → Int × Int) → (Nat → Int × Int))
    (hDel : IsFormalAdjoint N Del DelS) (_ : IsFormalAdjoint N Dbar DbarS)
    (heq : ∀ u, EqVec N (laplacian Dbar DbarS u) (laplacian Del DelS u))
    (u : Nat → Int × Int) (hu : IsZeroVec N (laplacian Dbar DbarS u)) :
    IsZeroVec N (Del u) ∧ IsZeroVec N (DelS u) := by
  have hlapDel : IsZeroVec N (laplacian Del DelS u) := fun k hk => by
    rw [← heq u k hk, hu k hk]
  exact (part1_laplacian_iff N Del DelS hDel u).mp hlapDel

private theorem part1_hodge_star_consequence (N : Nat)
    (Del DelS Dbar DbarS HStar : (Nat → Int × Int) → (Nat → Int × Int))
    (hDel : IsFormalAdjoint N Del DelS) (hDbar : IsFormalAdjoint N Dbar DbarS)
    (hHStar : ∀ u, IsZeroVec N (laplacian Dbar DbarS u) → IsZeroVec N (laplacian Dbar DbarS (HStar u)))
    (hRel : ∀ u, IsZeroVec N (DelS u) ↔ IsZeroVec N (Del (HStar u)))
    (hClosed : ∀ u, IsZeroVec N (laplacian Dbar DbarS u) → IsZeroVec N (Del u))
    (u : Nat → Int × Int) (hu : IsZeroVec N (laplacian Dbar DbarS u)) :
    IsZeroVec N (DelS u) ∧
    IsZeroVec N (laplacian Del DelS u) ∧
    IsZeroVec N (laplacian (fun v => vecAdd (Del v) (Dbar v))
      (fun v => vecAdd (DelS v) (DbarS v)) u) := by
  have hDelu : IsZeroVec N (Del u) := hClosed u hu
  have hDelSu : IsZeroVec N (DelS u) := (hRel u).mpr (hClosed (HStar u) (hHStar u hu))
  have hDbaru : IsZeroVec N (Dbar u) ∧ IsZeroVec N (DbarS u) :=
    (part1_laplacian_iff N Dbar DbarS hDbar u).mp hu
  have hlapDel : IsZeroVec N (laplacian Del DelS u) :=
    (part1_laplacian_iff N Del DelS hDel u).mpr ⟨hDelu, hDelSu⟩
  have hadjD : IsFormalAdjoint N (fun v => vecAdd (Del v) (Dbar v))
      (fun v => vecAdd (DelS v) (DbarS v)) := fun a b => by
    rw [vecInner_add_left, hDel a b, hDbar a b, vecInner_add_right]
  have hdu : IsZeroVec N (vecAdd (Del u) (Dbar u)) := fun k hk => by
    dsimp only [vecAdd]; rw [hDelu k hk, hDbaru.1 k hk]; rfl
  have hdsu : IsZeroVec N (vecAdd (DelS u) (DbarS u)) := fun k hk => by
    dsimp only [vecAdd]; rw [hDelSu k hk, hDbaru.2 k hk]; rfl
  have hlapD := (part1_laplacian_iff N _ _ hadjD u).mpr ⟨hdu, hdsu⟩
  exact ⟨hDelSu, hlapDel, hlapD⟩

private theorem quad211_eq (x y : Int) :
    2 * x * x + x * y + y * x + y * y = x * x + (x + y) * (x + y) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  have h2 : 2 * x * x = x * x + x * x := by
    rw [Int.mul_assoc]; have : (2 : Int) * (x * x) = x * x + x * x := by omega
    exact this
  omega

private theorem part1d_ddbar_metric_counterexample :
    (∀ u, IsZeroVec 5 (ddbarExDel (ddbarExDel u)) ∧
          IsZeroVec 5 (ddbarExDbar (ddbarExDbar u)) ∧
          IsZeroVec 5 (vecAdd (ddbarExDel (ddbarExDbar u)) (ddbarExDbar (ddbarExDel u)))) ∧
    (∀ u, IsZeroVec 5 (ddbarExDel u) → (∃ v, EqVec 5 u (ddbarExDbar v)) →
          ∃ w, EqVec 5 u (ddbarExDel (ddbarExDbar w))) ∧
    (∀ u, IsZeroVec 5 (ddbarExDbar u) → (∃ v, EqVec 5 u (ddbarExDel v)) →
          ∃ w, EqVec 5 u (ddbarExDel (ddbarExDbar w))) ∧
    (∀ u v, ddbarExMetric u v = ddbarExMetric v u) ∧
    (∀ u, 0 ≤ ddbarExMetric u u ∧ (ddbarExMetric u u = 0 ↔ IsZeroVec 5 u)) ∧
    IsZeroVec 5 (ddbarExDbar ddbarExCounterVec) ∧
    (∀ v, ddbarExMetric ddbarExCounterVec (ddbarExDbar v) = 0) ∧
    ddbarExDel ddbarExCounterVec 3 ≠ ziZero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    refine ⟨?_, ?_, ?_⟩
    · intro k hk; dsimp only [ddbarExDel]
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | k + 5 => omega
    · intro k hk; dsimp only [ddbarExDbar]
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | k + 5 => omega
    · intro k hk; dsimp only [vecAdd, ddbarExDel, ddbarExDbar]
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 =>
        change ziAdd (u 0) (ziNeg (u 0)) = ziZero
        cases u 0; dsimp only [ziAdd, ziNeg, ziZero]
        exact Prod.ext (by omega) (by omega)
      | 4 => rfl
      | k + 5 => omega
  · intro u hdel ⟨v, hv⟩
    have hu2 : u 2 = ziZero := by
      have := hdel 3 (by omega); dsimp only [ddbarExDel] at this; exact this
    refine ⟨fun k => if k = 0 then u 3 else ziZero, fun k hk => ?_⟩
    match k with
    | 0 => exact hv 0 (by omega)
    | 1 => exact hv 1 (by omega)
    | 2 => exact hu2
    | 3 => rfl
    | 4 => exact hv 4 (by omega)
    | k + 5 => omega
  · intro u hdbar ⟨v, hv⟩
    have hu1 : u 1 = ziZero := by
      have := hdbar 3 (by omega); change ziNeg (u 1) = ziZero at this
      cases h1 : u 1 with | mk a b =>
      rw [h1] at this; dsimp only [ziNeg, ziZero] at this
      have ha := congrArg Prod.fst this; have hb := congrArg Prod.snd this
      dsimp only at ha hb; dsimp only [ziZero]; exact Prod.ext (by omega) (by omega)
    refine ⟨fun k => if k = 0 then u 3 else ziZero, fun k hk => ?_⟩
    match k with
    | 0 => exact hv 0 (by omega)
    | 1 => exact hu1
    | 2 => exact hv 2 (by omega)
    | 3 => rfl
    | 4 => exact hv 4 (by omega)
    | k + 5 => omega
  · intro u v; dsimp only [ddbarExMetric]
    rw [Int.mul_comm (u 0).1 (v 0).1, Int.mul_comm (u 0).2 (v 0).2,
        Int.mul_comm (u 1).1 (v 1).1, Int.mul_comm (u 1).2 (v 1).2,
        Int.mul_comm (u 3).1 (v 3).1, Int.mul_comm (u 3).2 (v 3).2,
        Int.mul_assoc 2 (u 2).1 (v 2).1, Int.mul_comm (u 2).1 (v 2).1, ← Int.mul_assoc 2 (v 2).1 (u 2).1,
        Int.mul_comm (u 2).1 (v 4).1, Int.mul_comm (u 4).1 (v 2).1, Int.mul_comm (u 4).1 (v 4).1,
        Int.mul_assoc 2 (u 2).2 (v 2).2, Int.mul_comm (u 2).2 (v 2).2, ← Int.mul_assoc 2 (v 2).2 (u 2).2,
        Int.mul_comm (u 2).2 (v 4).2, Int.mul_comm (u 4).2 (v 2).2, Int.mul_comm (u 4).2 (v 4).2]
    omega
  · intro u
    have hrew : ddbarExMetric u u =
        ((u 0).1 * (u 0).1 + (u 0).2 * (u 0).2) +
        ((u 1).1 * (u 1).1 + (u 1).2 * (u 1).2) +
        ((u 3).1 * (u 3).1 + (u 3).2 * (u 3).2) +
        ((u 2).1 * (u 2).1 + ((u 2).1 + (u 4).1) * ((u 2).1 + (u 4).1)) +
        ((u 2).2 * (u 2).2 + ((u 2).2 + (u 4).2) * ((u 2).2 + (u 4).2)) := by
      dsimp only [ddbarExMetric]
      rw [quad211_eq (u 2).1 (u 4).1, quad211_eq (u 2).2 (u 4).2]
    have h0a := sq_nonneg_int (u 0).1; have h0b := sq_nonneg_int (u 0).2
    have h1a := sq_nonneg_int (u 1).1; have h1b := sq_nonneg_int (u 1).2
    have h3a := sq_nonneg_int (u 3).1; have h3b := sq_nonneg_int (u 3).2
    have h2a := sq_nonneg_int (u 2).1; have h24a := sq_nonneg_int ((u 2).1 + (u 4).1)
    have h2b := sq_nonneg_int (u 2).2; have h24b := sq_nonneg_int ((u 2).2 + (u 4).2)
    refine ⟨by omega, ?_⟩
    constructor
    · intro h0 k hk
      have z0a := sq_eq_zero_int (by omega : (u 0).1 * (u 0).1 = 0)
      have z0b := sq_eq_zero_int (by omega : (u 0).2 * (u 0).2 = 0)
      have z1a := sq_eq_zero_int (by omega : (u 1).1 * (u 1).1 = 0)
      have z1b := sq_eq_zero_int (by omega : (u 1).2 * (u 1).2 = 0)
      have z3a := sq_eq_zero_int (by omega : (u 3).1 * (u 3).1 = 0)
      have z3b := sq_eq_zero_int (by omega : (u 3).2 * (u 3).2 = 0)
      have z2a := sq_eq_zero_int (by omega : (u 2).1 * (u 2).1 = 0)
      have z24a := sq_eq_zero_int (by omega : ((u 2).1 + (u 4).1) * ((u 2).1 + (u 4).1) = 0)
      have z2b := sq_eq_zero_int (by omega : (u 2).2 * (u 2).2 = 0)
      have z24b := sq_eq_zero_int (by omega : ((u 2).2 + (u 4).2) * ((u 2).2 + (u 4).2) = 0)
      match k with
      | 0 => exact Prod.ext z0a z0b
      | 1 => exact Prod.ext z1a z1b
      | 2 => exact Prod.ext z2a z2b
      | 3 => exact Prod.ext z3a z3b
      | 4 =>
        cases h4 : u 4 with | mk a b =>
        rw [h4] at z24a z24b; dsimp only at z24a z24b
        dsimp only [ziZero]; exact Prod.ext (by omega) (by omega)
      | k + 5 => omega
    · intro hz
      rw [hrew, hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega), hz 4 (by omega)]
      rfl
  · intro k hk; dsimp only [ddbarExDbar, ddbarExCounterVec]
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | k + 5 => omega
  · intro v; dsimp only [ddbarExMetric, ddbarExCounterVec, ddbarExDbar, ziZero]; simp; omega
  · intro h; have : (ddbarExDel ddbarExCounterVec 3).1 = 1 := by decide
    rw [h] at this; exact absurd this (by decide)

end Part1

/-! ### Section 3: Parts 2, 3, 4 — Kasuya's 64-Dim Non-Kähler Solvmanifold -/

section Kasuya

/-- Total Kasuya weight of a 6-bit monomial mask `m`. -/
private def kasuyaWeight (m : Nat) : Int :=
  kasuyaBitWeight 1 * (if hasBit m 1 then 1 else 0) +
  kasuyaBitWeight 2 * (if hasBit m 2 then 1 else 0) +
  kasuyaBitWeight 4 * (if hasBit m 4 then 1 else 0) +
  kasuyaBitWeight 5 * (if hasBit m 5 then 1 else 0)

private theorem kasuyaDelMat_closed_fin :
    ∀ (dst src : Fin 64),
      kasuyaDelMat dst.1 src.1 =
        if !hasBit src.1 0 && dst.1 == src.1 + 1 then kasuyaWeight src.1 else 0 := by
  decide

private theorem kasuyaDbarMat_closed_fin :
    ∀ (dst src : Fin 64),
      kasuyaDbarMat dst.1 src.1 =
        if !hasBit src.1 3 && dst.1 == src.1 + 8 then
          signPow (bidegP src.1) * kasuyaWeight src.1
        else 0 := by
  decide

private theorem applyMat64_adjoint (M : Nat → Nat → Int) :
    IsFormalAdjoint 64 (applyMat64 M) (applyMat64T M) := by
  intro u v
  dsimp only [vecInner, applyMat64, applyMat64T]
  have hL : iSum 64 (fun i => (ziSum 64 (fun j => ziSmul (M i j) (u j))).1 * (v i).1 +
        (ziSum 64 (fun j => ziSmul (M i j) (u j))).2 * (v i).2) =
      iSum 64 (fun i => iSum 64 (fun j => M i j * ((u j).1 * (v i).1 + (u j).2 * (v i).2))) := by
    apply iSum_congr; intro i _
    rw [ziSum_fst, ziSum_snd]
    have h1 : iSum 64 (fun j => (ziSmul (M i j) (u j)).1) * (v i).1 =
        iSum 64 (fun j => M i j * ((u j).1 * (v i).1)) := by
      rw [Int.mul_comm, iSum_mul_left]
      apply iSum_congr; intro j _; dsimp only [ziSmul]
      rw [Int.mul_comm (v i).1, Int.mul_assoc]
    have h2 : iSum 64 (fun j => (ziSmul (M i j) (u j)).2) * (v i).2 =
        iSum 64 (fun j => M i j * ((u j).2 * (v i).2)) := by
      rw [Int.mul_comm, iSum_mul_left]
      apply iSum_congr; intro j _; dsimp only [ziSmul]
      rw [Int.mul_comm (v i).2, Int.mul_assoc]
    rw [h1, h2, ← iSum_add]
    apply iSum_congr; intro j _; rw [Int.mul_add]
  have hR : iSum 64 (fun j => (u j).1 * (ziSum 64 (fun i => ziSmul (M i j) (v i))).1 +
        (u j).2 * (ziSum 64 (fun i => ziSmul (M i j) (v i))).2) =
      iSum 64 (fun j => iSum 64 (fun i => M i j * ((u j).1 * (v i).1 + (u j).2 * (v i).2))) := by
    apply iSum_congr; intro j _
    rw [ziSum_fst, ziSum_snd, iSum_mul_left, iSum_mul_left, ← iSum_add]
    apply iSum_congr; intro i _; dsimp only [ziSmul]
    rw [← Int.mul_assoc (u j).1, Int.mul_comm (u j).1 (M i j), Int.mul_assoc,
        ← Int.mul_assoc (u j).2, Int.mul_comm (u j).2 (M i j), Int.mul_assoc, ← Int.mul_add]
  rw [hL, hR, iSum_swap]

private theorem kasuyaDel_eval (u : Nat → Int × Int) {m : Nat} (hm : m < 64) :
    kasuyaDel u m =
      if hasBit m 0 then ziSmul (kasuyaWeight (m - 1)) (u (m - 1)) else ziZero := by
  dsimp only [kasuyaDel, applyMat64]
  by_cases hb : hasBit m 0 = true
  · rw [if_pos hb]
    have hm1 : m - 1 < 64 := by omega
    have hnot : hasBit (m - 1) 0 = false := by
      have : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit (k.1 - 1) 0 = false := by decide
      exact this ⟨m, hm⟩ hb
    have hadd : m - 1 + 1 = m := by
      have : ∀ k : Fin 64, hasBit k.1 0 = true → k.1 - 1 + 1 = k.1 := by decide
      exact this ⟨m, hm⟩ hb
    have hcongr : ziSum 64 (fun src => ziSmul (kasuyaDelMat m src) (u src)) =
        ziSum 64 (fun src => if src = m - 1 then ziSmul (kasuyaWeight (m - 1)) (u src) else ziZero) := by
      apply ziSum_congr; intro src hsrc
      rw [kasuyaDelMat_closed_fin ⟨m, hm⟩ ⟨src, hsrc⟩]
      by_cases hse : src = m - 1
      · subst hse; rw [if_pos rfl]; simp [hnot, hadd]
      · rw [if_neg hse]
        have hcond : (!hasBit src 0 && m == src + 1) = false := by
          cases hb0 : hasBit src 0
          · simp only [Bool.not_false, Bool.true_and, beq_eq_false_iff_ne]; omega
          · rfl
        rw [hcond]; exact ziZero_smul (u src)
    rw [hcongr, ziSum_single hm1]
  · rw [if_neg hb]
    rw [ziSum_congr (g := fun _ => ziZero) (fun src hsrc => by
      rw [kasuyaDelMat_closed_fin ⟨m, hm⟩ ⟨src, hsrc⟩]
      have hcond : (!hasBit src 0 && m == src + 1) = false := by
        have : ∀ a b : Fin 64, hasBit a.1 0 = false → (!hasBit b.1 0 && a.1 == b.1 + 1) = false := by decide
        have hb' : hasBit m 0 = false := by cases h : hasBit m 0 <;> simp_all
        exact this ⟨m, hm⟩ ⟨src, hsrc⟩ hb'
      rw [hcond]; exact ziZero_smul (u src)), ziSum_zero]

private theorem kasuyaDelStar_eval (u : Nat → Int × Int) {m : Nat} (hm : m < 64) :
    kasuyaDelStar u m =
      if !hasBit m 0 then ziSmul (kasuyaWeight m) (u (m + 1)) else ziZero := by
  dsimp only [kasuyaDelStar, applyMat64T]
  by_cases hb : (!hasBit m 0) = true
  · rw [if_pos hb]
    have hm1 : m + 1 < 64 := by
      have : ∀ k : Fin 64, (!hasBit k.1 0) = true → k.1 + 1 < 64 := by decide
      exact this ⟨m, hm⟩ hb
    have hcongr : ziSum 64 (fun src => ziSmul (kasuyaDelMat src m) (u src)) =
        ziSum 64 (fun src => if src = m + 1 then ziSmul (kasuyaWeight m) (u src) else ziZero) := by
      apply ziSum_congr; intro src hsrc
      rw [kasuyaDelMat_closed_fin ⟨src, hsrc⟩ ⟨m, hm⟩]
      by_cases hse : src = m + 1
      · subst hse; rw [if_pos rfl]; simp [hb]
      · rw [if_neg hse]
        have hcond : (!hasBit m 0 && src == m + 1) = false := by
          simp only [hb, Bool.true_and, beq_eq_false_iff_ne]; exact hse
        rw [hcond]; exact ziZero_smul (u src)
    rw [hcongr, ziSum_single hm1]
  · rw [if_neg hb]
    rw [ziSum_congr (g := fun _ => ziZero) (fun src hsrc => by
      rw [kasuyaDelMat_closed_fin ⟨src, hsrc⟩ ⟨m, hm⟩]
      have hbf : (!hasBit m 0) = false := by cases h : !hasBit m 0 <;> simp_all
      simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ziZero_smul (u src)), ziSum_zero]

private theorem kasuyaDbar_eval (u : Nat → Int × Int) {m : Nat} (hm : m < 64) :
    kasuyaDbar u m =
      if hasBit m 3 then
        ziSmul (signPow (bidegP (m - 8)) * kasuyaWeight (m - 8)) (u (m - 8))
      else ziZero := by
  dsimp only [kasuyaDbar, applyMat64]
  by_cases hb : hasBit m 3 = true
  · rw [if_pos hb]
    have hm8 : m - 8 < 64 := by omega
    have hnot : hasBit (m - 8) 3 = false := by
      have : ∀ k : Fin 64, hasBit k.1 3 = true → hasBit (k.1 - 8) 3 = false := by decide
      exact this ⟨m, hm⟩ hb
    have hadd : m - 8 + 8 = m := by
      have : ∀ k : Fin 64, hasBit k.1 3 = true → k.1 - 8 + 8 = k.1 := by decide
      exact this ⟨m, hm⟩ hb
    have hcongr : ziSum 64 (fun src => ziSmul (kasuyaDbarMat m src) (u src)) =
        ziSum 64 (fun src => if src = m - 8 then
          ziSmul (signPow (bidegP (m - 8)) * kasuyaWeight (m - 8)) (u src) else ziZero) := by
      apply ziSum_congr; intro src hsrc
      rw [kasuyaDbarMat_closed_fin ⟨m, hm⟩ ⟨src, hsrc⟩]
      by_cases hse : src = m - 8
      · subst hse; rw [if_pos rfl]; simp [hnot, hadd]
      · rw [if_neg hse]
        have hcond : (!hasBit src 3 && m == src + 8) = false := by
          cases hb3 : hasBit src 3
          · simp only [Bool.not_false, Bool.true_and, beq_eq_false_iff_ne]; omega
          · rfl
        rw [hcond]; exact ziZero_smul (u src)
    rw [hcongr, ziSum_single hm8]
  · rw [if_neg hb]
    rw [ziSum_congr (g := fun _ => ziZero) (fun src hsrc => by
      rw [kasuyaDbarMat_closed_fin ⟨m, hm⟩ ⟨src, hsrc⟩]
      have hcond : (!hasBit src 3 && m == src + 8) = false := by
        have : ∀ a b : Fin 64, hasBit a.1 3 = false → (!hasBit b.1 3 && a.1 == b.1 + 8) = false := by decide
        have hb' : hasBit m 3 = false := by cases h : hasBit m 3 <;> simp_all
        exact this ⟨m, hm⟩ ⟨src, hsrc⟩ hb'
      rw [hcond]; exact ziZero_smul (u src)), ziSum_zero]

private theorem kasuyaDbarStar_eval (u : Nat → Int × Int) {m : Nat} (hm : m < 64) :
    kasuyaDbarStar u m =
      if !hasBit m 3 then
        ziSmul (signPow (bidegP m) * kasuyaWeight m) (u (m + 8))
      else ziZero := by
  dsimp only [kasuyaDbarStar, applyMat64T]
  by_cases hb : (!hasBit m 3) = true
  · rw [if_pos hb]
    have hm8 : m + 8 < 64 := by
      have : ∀ k : Fin 64, (!hasBit k.1 3) = true → k.1 + 8 < 64 := by decide
      exact this ⟨m, hm⟩ hb
    have hcongr : ziSum 64 (fun src => ziSmul (kasuyaDbarMat src m) (u src)) =
        ziSum 64 (fun src => if src = m + 8 then
          ziSmul (signPow (bidegP m) * kasuyaWeight m) (u src) else ziZero) := by
      apply ziSum_congr; intro src hsrc
      rw [kasuyaDbarMat_closed_fin ⟨src, hsrc⟩ ⟨m, hm⟩]
      by_cases hse : src = m + 8
      · subst hse; rw [if_pos rfl]; simp [hb]
      · rw [if_neg hse]
        have hcond : (!hasBit m 3 && src == m + 8) = false := by
          simp only [hb, Bool.true_and, beq_eq_false_iff_ne]; exact hse
        rw [hcond]; exact ziZero_smul (u src)
    rw [hcongr, ziSum_single hm8]
  · rw [if_neg hb]
    rw [ziSum_congr (g := fun _ => ziZero) (fun src hsrc => by
      rw [kasuyaDbarMat_closed_fin ⟨src, hsrc⟩ ⟨m, hm⟩]
      have hbf : (!hasBit m 3) = false := by cases h : !hasBit m 3 <;> simp_all
      simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ziZero_smul (u src)), ziSum_zero]

private theorem kasuyaWeight_sub1 :
    ∀ k : Fin 64, hasBit k.1 0 = true → kasuyaWeight (k.1 - 1) = kasuyaWeight k.1 := by decide

private theorem kasuyaWeight_sub8 :
    ∀ k : Fin 64, hasBit k.1 3 = true → kasuyaWeight (k.1 - 8) = kasuyaWeight k.1 := by decide

private theorem signPow_sq (k : Nat) : signPow k * signPow k = 1 := by
  dsimp only [signPow]; cases h : (k % 2 == 0) <;> rfl

private theorem kasuyaLapDel_diag (u : Nat → Int × Int) {m : Nat} (hm : m < 64) :
    kasuyaLapDel u m = ziSmul (kasuyaWeight m * kasuyaWeight m) (u m) := by
  dsimp only [kasuyaLapDel, laplacian, vecAdd]
  rw [kasuyaDel_eval _ hm, kasuyaDelStar_eval _ hm]
  cases hb : hasBit m 0
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, ziZero_add]
    have hm1 : m + 1 < 64 := (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → k.1 + 1 < 64) ⟨m, hm⟩ hb
    have hb1 : hasBit (m + 1) 0 = true :=
      (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → hasBit (k.1 + 1) 0 = true) ⟨m, hm⟩ hb
    rw [kasuyaDel_eval _ hm1, if_pos hb1]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub, ziSmul_smul]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ziAdd_zero]
    have hm1 : m - 1 < 64 := by omega
    have hb1 : (!hasBit (m - 1) 0) = true :=
      (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → (!hasBit (k.1 - 1) 0) = true) ⟨m, hm⟩ hb
    have hadd : m - 1 + 1 = m :=
      (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → k.1 - 1 + 1 = k.1) ⟨m, hm⟩ hb
    rw [kasuyaDelStar_eval _ hm1, if_pos hb1, hadd, ziSmul_smul, kasuyaWeight_sub1 ⟨m, hm⟩ hb]

private theorem kasuyaLapDbar_diag (u : Nat → Int × Int) {m : Nat} (hm : m < 64) :
    kasuyaLapDbar u m = ziSmul (kasuyaWeight m * kasuyaWeight m) (u m) := by
  dsimp only [kasuyaLapDbar, laplacian, vecAdd]
  rw [kasuyaDbar_eval _ hm, kasuyaDbarStar_eval _ hm]
  cases hb : hasBit m 3
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, ziZero_add]
    have hm8 : m + 8 < 64 := (by decide : ∀ k : Fin 64, hasBit k.1 3 = false → k.1 + 8 < 64) ⟨m, hm⟩ hb
    have hb8 : hasBit (m + 8) 3 = true :=
      (by decide : ∀ k : Fin 64, hasBit k.1 3 = false → hasBit (k.1 + 8) 3 = true) ⟨m, hm⟩ hb
    rw [kasuyaDbar_eval _ hm8, if_pos hb8]
    have hsub : m + 8 - 8 = m := by omega
    rw [hsub, ziSmul_smul]
    have hcoeff : (signPow (bidegP m) * kasuyaWeight m) * (signPow (bidegP m) * kasuyaWeight m) =
        kasuyaWeight m * kasuyaWeight m := by
      rw [Int.mul_assoc, ← Int.mul_assoc (kasuyaWeight m), Int.mul_comm (kasuyaWeight m) (signPow (bidegP m)),
          Int.mul_assoc (signPow (bidegP m)), ← Int.mul_assoc, signPow_sq, Int.one_mul]
    rw [hcoeff]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ziAdd_zero]
    have hm8 : m - 8 < 64 := by omega
    have hb8 : (!hasBit (m - 8) 3) = true :=
      (by decide : ∀ k : Fin 64, hasBit k.1 3 = true → (!hasBit (k.1 - 8) 3) = true) ⟨m, hm⟩ hb
    have hadd : m - 8 + 8 = m :=
      (by decide : ∀ k : Fin 64, hasBit k.1 3 = true → k.1 - 8 + 8 = k.1) ⟨m, hm⟩ hb
    rw [kasuyaDbarStar_eval _ hm8, if_pos hb8, hadd, ziSmul_smul, kasuyaWeight_sub8 ⟨m, hm⟩ hb]
    have hcoeff : (signPow (bidegP (m - 8)) * kasuyaWeight m) * (signPow (bidegP (m - 8)) * kasuyaWeight m) =
        kasuyaWeight m * kasuyaWeight m := by
      rw [Int.mul_assoc, ← Int.mul_assoc (kasuyaWeight m), Int.mul_comm (kasuyaWeight m) (signPow (bidegP (m - 8))),
          Int.mul_assoc (signPow (bidegP (m - 8))), ← Int.mul_assoc, signPow_sq, Int.one_mul]
    rw [hcoeff]

private theorem kasuya_bicomplex (u : Nat → Int × Int) :
    IsZeroVec 64 (kasuyaDel (kasuyaDel u)) ∧
    IsZeroVec 64 (kasuyaDbar (kasuyaDbar u)) ∧
    IsZeroVec 64 (vecAdd (kasuyaDel (kasuyaDbar u)) (kasuyaDbar (kasuyaDel u))) ∧
    IsZeroVec 64 (kasuyaD (kasuyaD u)) := by
  have hdd : IsZeroVec 64 (kasuyaDel (kasuyaDel u)) := fun m hm => by
    rw [kasuyaDel_eval _ hm]
    cases hb : hasBit m 0
    · rfl
    · simp only [↓reduceIte]
      have hm1 : m - 1 < 64 := by omega
      have hb1 : hasBit (m - 1) 0 = false :=
        (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit (k.1 - 1) 0 = false) ⟨m, hm⟩ hb
      rw [kasuyaDel_eval _ hm1, hb1]; exact ziSmul_zero _
  have hbb : IsZeroVec 64 (kasuyaDbar (kasuyaDbar u)) := fun m hm => by
    rw [kasuyaDbar_eval _ hm]
    cases hb : hasBit m 3
    · rfl
    · simp only [↓reduceIte]
      have hm8 : m - 8 < 64 := by omega
      have hb8 : hasBit (m - 8) 3 = false :=
        (by decide : ∀ k : Fin 64, hasBit k.1 3 = true → hasBit (k.1 - 8) 3 = false) ⟨m, hm⟩ hb
      rw [kasuyaDbar_eval _ hm8, hb8]; exact ziSmul_zero _
  have hanti : IsZeroVec 64 (vecAdd (kasuyaDel (kasuyaDbar u)) (kasuyaDbar (kasuyaDel u))) := fun m hm => by
    dsimp only [vecAdd]
    rw [kasuyaDel_eval _ hm, kasuyaDbar_eval _ hm]
    cases hb0 : hasBit m 0
    · simp only [Bool.false_eq_true, ↓reduceIte, ziZero_add]
      cases hb3 : hasBit m 3
      · rfl
      · simp only [↓reduceIte]
        have hm8 : m - 8 < 64 := by omega
        have hb0' : hasBit (m - 8) 0 = false :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → hasBit k.1 3 = true → hasBit (k.1 - 8) 0 = false)
            ⟨m, hm⟩ hb0 hb3
        rw [kasuyaDel_eval _ hm8, hb0']; exact ziSmul_zero _
    · simp only [↓reduceIte]
      cases hb3 : hasBit m 3
      · simp only [Bool.false_eq_true, ↓reduceIte, ziAdd_zero]
        have hm1 : m - 1 < 64 := by omega
        have hb3' : hasBit (m - 1) 3 = false :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = false → hasBit (k.1 - 1) 3 = false)
            ⟨m, hm⟩ hb0 hb3
        rw [kasuyaDbar_eval _ hm1, hb3']; exact ziSmul_zero _
      · simp only [↓reduceIte]
        have hm1 : m - 1 < 64 := by omega
        have hm8 : m - 8 < 64 := by omega
        have hb3' : hasBit (m - 1) 3 = true :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = true → hasBit (k.1 - 1) 3 = true)
            ⟨m, hm⟩ hb0 hb3
        have hb0' : hasBit (m - 8) 0 = true :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = true → hasBit (k.1 - 8) 0 = true)
            ⟨m, hm⟩ hb0 hb3
        rw [kasuyaDbar_eval _ hm1, if_pos hb3', kasuyaDel_eval _ hm8, if_pos hb0',
            ziSmul_smul, ziSmul_smul]
        have hidx : m - 1 - 8 = m - 8 - 1 := by omega
        have hsign : signPow (bidegP (m - 1 - 8)) = -signPow (bidegP (m - 8)) :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = true →
            signPow (bidegP (k.1 - 1 - 8)) = -signPow (bidegP (k.1 - 8))) ⟨m, hm⟩ hb0 hb3
        have hw : kasuyaWeight (m - 1) = kasuyaWeight (m - 8 - 1) ∧
                  kasuyaWeight (m - 1 - 8) = kasuyaWeight (m - 8 - 1) ∧
                  kasuyaWeight (m - 8) = kasuyaWeight (m - 8 - 1) :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = true →
            kasuyaWeight (k.1 - 1) = kasuyaWeight (k.1 - 8 - 1) ∧
            kasuyaWeight (k.1 - 1 - 8) = kasuyaWeight (k.1 - 8 - 1) ∧
            kasuyaWeight (k.1 - 8) = kasuyaWeight (k.1 - 8 - 1)) ⟨m, hm⟩ hb0 hb3
        rw [hsign, hidx, hw.1, hw.2.2]
        cases u (m - 8 - 1) with | mk a b =>
        dsimp only [ziSmul, ziAdd, ziZero]
        have hc : kasuyaWeight (m - 8 - 1) * (-signPow (bidegP (m - 8)) * kasuyaWeight (m - 8 - 1)) =
            -(signPow (bidegP (m - 8)) * kasuyaWeight (m - 8 - 1) * kasuyaWeight (m - 8 - 1)) := by
          rw [Int.neg_mul, Int.mul_neg, Int.mul_comm (kasuyaWeight (m - 8 - 1))]
        rw [hc, Int.neg_mul, Int.neg_mul]
        exact Prod.ext (by omega) (by omega)
  have hDD : IsZeroVec 64 (kasuyaD (kasuyaD u)) := fun m hm => by
    have hD_eq : kasuyaD u = vecAdd (kasuyaDel u) (kasuyaDbar u) := rfl
    have hdel_add : ∀ a b : Nat → Int × Int, kasuyaDel (vecAdd a b) m = vecAdd (kasuyaDel a) (kasuyaDel b) m := by
      intro a b; dsimp only [vecAdd]; rw [kasuyaDel_eval _ hm, kasuyaDel_eval _ hm, kasuyaDel_eval _ hm]
      cases hasBit m 0
      · rfl
      · simp only [↓reduceIte]; exact ziSmul_add _ _ _
    have hdbar_add : ∀ a b : Nat → Int × Int, kasuyaDbar (vecAdd a b) m = vecAdd (kasuyaDbar a) (kasuyaDbar b) m := by
      intro a b; dsimp only [vecAdd]; rw [kasuyaDbar_eval _ hm, kasuyaDbar_eval _ hm, kasuyaDbar_eval _ hm]
      cases hasBit m 3
      · rfl
      · simp only [↓reduceIte]; exact ziSmul_add _ _ _
    change ziAdd (kasuyaDel (kasuyaD u) m) (kasuyaDbar (kasuyaD u) m) = ziZero
    rw [hD_eq, hdel_add, hdbar_add]
    dsimp only [vecAdd]
    rw [hdd m hm, hbb m hm, ziZero_add, ziAdd_zero]
    exact hanti m hm
  exact ⟨hdd, hbb, hanti, hDD⟩

private theorem kasuyaLapD_diag (u : Nat → Int × Int) {m : Nat} (hm : m < 64) :
    kasuyaLapD u m = vecSmul 2 (kasuyaLapDbar u) m := by
  dsimp only [kasuyaLapD, laplacian, vecAdd, vecSmul]
  have hcross1 : vecAdd (kasuyaDel (kasuyaDbarStar u)) (kasuyaDbarStar (kasuyaDel u)) m = ziZero := by
    dsimp only [vecAdd]
    rw [kasuyaDel_eval _ hm, kasuyaDbarStar_eval _ hm]
    cases hb0 : hasBit m 0
    · simp only [Bool.false_eq_true, ↓reduceIte, ziZero_add]
      cases hb3 : hasBit m 3
      · simp only [Bool.not_false, ↓reduceIte]
        have hm8 : m + 8 < 64 := (by decide : ∀ k : Fin 64, hasBit k.1 3 = false → k.1 + 8 < 64) ⟨m, hm⟩ hb3
        have hb0' : hasBit (m + 8) 0 = false :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → hasBit k.1 3 = false → hasBit (k.1 + 8) 0 = false)
            ⟨m, hm⟩ hb0 hb3
        rw [kasuyaDel_eval _ hm8, hb0']; exact ziSmul_zero _
      · rfl
    · simp only [↓reduceIte]
      cases hb3 : hasBit m 3
      · simp only [Bool.not_false, ↓reduceIte]
        have hm1 : m - 1 < 64 := by omega
        have hm8 : m + 8 < 64 := (by decide : ∀ k : Fin 64, hasBit k.1 3 = false → k.1 + 8 < 64) ⟨m, hm⟩ hb3
        have hb3' : (!hasBit (m - 1) 3) = true :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = false → (!hasBit (k.1 - 1) 3) = true)
            ⟨m, hm⟩ hb0 hb3
        have hb0' : hasBit (m + 8) 0 = true :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = false → hasBit (k.1 + 8) 0 = true)
            ⟨m, hm⟩ hb0 hb3
        rw [kasuyaDbarStar_eval _ hm1, if_pos hb3', kasuyaDel_eval _ hm8, if_pos hb0',
            ziSmul_smul, ziSmul_smul]
        have hidx : m - 1 + 8 = m + 8 - 1 :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → k.1 - 1 + 8 = k.1 + 8 - 1) ⟨m, hm⟩ hb0
        have hsign : signPow (bidegP (m - 1)) = -signPow (bidegP m) :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = false →
            signPow (bidegP (k.1 - 1)) = -signPow (bidegP k.1)) ⟨m, hm⟩ hb0 hb3
        have hw : kasuyaWeight (m - 1) = kasuyaWeight m ∧
                  kasuyaWeight (m + 8 - 1) = kasuyaWeight m :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = false →
            kasuyaWeight (k.1 - 1) = kasuyaWeight k.1 ∧
            kasuyaWeight (k.1 + 8 - 1) = kasuyaWeight k.1) ⟨m, hm⟩ hb0 hb3
        rw [hidx, hsign, hw.1, hw.2]
        cases u (m + 8 - 1) with | mk a b =>
        dsimp only [ziSmul, ziAdd, ziZero]
        have hc : kasuyaWeight m * (-signPow (bidegP m) * kasuyaWeight m) =
            -(signPow (bidegP m) * kasuyaWeight m * kasuyaWeight m) := by
          rw [Int.neg_mul, Int.mul_neg, Int.mul_comm (kasuyaWeight m)]
        rw [hc, Int.neg_mul, Int.neg_mul]
        exact Prod.ext (by omega) (by omega)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ziAdd_zero]
        have hm1 : m - 1 < 64 := by omega
        have hb3' : (!hasBit (m - 1) 3) = false :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = true → (!hasBit (k.1 - 1) 3) = false)
            ⟨m, hm⟩ hb0 hb3
        rw [kasuyaDbarStar_eval _ hm1, hb3']; exact ziSmul_zero _
  have hcross2 : vecAdd (kasuyaDbar (kasuyaDelStar u)) (kasuyaDelStar (kasuyaDbar u)) m = ziZero := by
    dsimp only [vecAdd]
    rw [kasuyaDbar_eval _ hm, kasuyaDelStar_eval _ hm]
    cases hb3 : hasBit m 3
    · simp only [Bool.false_eq_true, ↓reduceIte, ziZero_add]
      cases hb0 : hasBit m 0
      · simp only [Bool.not_false, ↓reduceIte]
        have hm1 : m + 1 < 64 := (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → k.1 + 1 < 64) ⟨m, hm⟩ hb0
        have hb3' : hasBit (m + 1) 3 = false :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → hasBit k.1 3 = false → hasBit (k.1 + 1) 3 = false)
            ⟨m, hm⟩ hb0 hb3
        rw [kasuyaDbar_eval _ hm1, hb3']; exact ziSmul_zero _
      · rfl
    · simp only [↓reduceIte]
      cases hb0 : hasBit m 0
      · simp only [Bool.not_false, ↓reduceIte]
        have hm8 : m - 8 < 64 := by omega
        have hm1 : m + 1 < 64 := (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → k.1 + 1 < 64) ⟨m, hm⟩ hb0
        have hb0' : (!hasBit (m - 8) 0) = true :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → hasBit k.1 3 = true → (!hasBit (k.1 - 8) 0) = true)
            ⟨m, hm⟩ hb0 hb3
        have hb3' : hasBit (m + 1) 3 = true :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → hasBit k.1 3 = true → hasBit (k.1 + 1) 3 = true)
            ⟨m, hm⟩ hb0 hb3
        rw [kasuyaDelStar_eval _ hm8, if_pos hb0', kasuyaDbar_eval _ hm1, if_pos hb3',
            ziSmul_smul, ziSmul_smul]
        have hidx : m - 8 + 1 = m + 1 - 8 :=
          (by decide : ∀ k : Fin 64, hasBit k.1 3 = true → k.1 - 8 + 1 = k.1 + 1 - 8) ⟨m, hm⟩ hb3
        have hsign : signPow (bidegP (m + 1 - 8)) = -signPow (bidegP (m - 8)) :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → hasBit k.1 3 = true →
            signPow (bidegP (k.1 + 1 - 8)) = -signPow (bidegP (k.1 - 8))) ⟨m, hm⟩ hb0 hb3
        have hw : kasuyaWeight (m - 8) = kasuyaWeight m ∧
                  kasuyaWeight (m + 1 - 8) = kasuyaWeight m :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → hasBit k.1 3 = true →
            kasuyaWeight (k.1 - 8) = kasuyaWeight k.1 ∧
            kasuyaWeight (k.1 + 1 - 8) = kasuyaWeight k.1) ⟨m, hm⟩ hb0 hb3
        rw [hidx, hsign, hw.1, hw.2]
        cases u (m + 1 - 8) with | mk a b =>
        dsimp only [ziSmul, ziAdd, ziZero]
        have hc : kasuyaWeight m * (-signPow (bidegP (m - 8)) * kasuyaWeight m) =
            -(signPow (bidegP (m - 8)) * kasuyaWeight m * kasuyaWeight m) := by
          rw [Int.neg_mul, Int.mul_neg, Int.mul_comm (kasuyaWeight m)]
        rw [hc, Int.neg_mul, Int.neg_mul]
        exact Prod.ext (by omega) (by omega)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ziAdd_zero]
        have hm8 : m - 8 < 64 := by omega
        have hb0' : (!hasBit (m - 8) 0) = false :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = true → (!hasBit (k.1 - 8) 0) = false)
            ⟨m, hm⟩ hb0 hb3
        rw [kasuyaDelStar_eval _ hm8, hb0']; exact ziSmul_zero _
  have hdel_add : ∀ a b : Nat → Int × Int, kasuyaDel (vecAdd a b) m = vecAdd (kasuyaDel a) (kasuyaDel b) m := by
    intro a b; dsimp only [vecAdd]; rw [kasuyaDel_eval _ hm, kasuyaDel_eval _ hm, kasuyaDel_eval _ hm]
    cases hasBit m 0
    · rfl
    · simp only [↓reduceIte]; exact ziSmul_add _ _ _
  have hdbar_add : ∀ a b : Nat → Int × Int, kasuyaDbar (vecAdd a b) m = vecAdd (kasuyaDbar a) (kasuyaDbar b) m := by
    intro a b; dsimp only [vecAdd]; rw [kasuyaDbar_eval _ hm, kasuyaDbar_eval _ hm, kasuyaDbar_eval _ hm]
    cases hasBit m 3
    · rfl
    · simp only [↓reduceIte]; exact ziSmul_add _ _ _
  have hdelS_add : ∀ a b : Nat → Int × Int, kasuyaDelStar (vecAdd a b) m = vecAdd (kasuyaDelStar a) (kasuyaDelStar b) m := by
    intro a b; dsimp only [vecAdd]; rw [kasuyaDelStar_eval _ hm, kasuyaDelStar_eval _ hm, kasuyaDelStar_eval _ hm]
    cases !hasBit m 0
    · rfl
    · simp only [↓reduceIte]; exact ziSmul_add _ _ _
  have hdbarS_add : ∀ a b : Nat → Int × Int, kasuyaDbarStar (vecAdd a b) m = vecAdd (kasuyaDbarStar a) (kasuyaDbarStar b) m := by
    intro a b; dsimp only [vecAdd]; rw [kasuyaDbarStar_eval _ hm, kasuyaDbarStar_eval _ hm, kasuyaDbarStar_eval _ hm]
    cases !hasBit m 3
    · rfl
    · simp only [↓reduceIte]; exact ziSmul_add _ _ _
  have hD_eq : kasuyaD u = vecAdd (kasuyaDel u) (kasuyaDbar u) := rfl
  have hDS_eq : kasuyaDStar u = vecAdd (kasuyaDelStar u) (kasuyaDbarStar u) := rfl
  change ziAdd (ziAdd (kasuyaDel (kasuyaDStar u) m) (kasuyaDbar (kasuyaDStar u) m))
      (ziAdd (kasuyaDelStar (kasuyaD u) m) (kasuyaDbarStar (kasuyaD u) m)) = ziSmul 2 (kasuyaLapDbar u m)
  rw [hDS_eq, hD_eq, hdel_add, hdbar_add, hdelS_add, hdbarS_add]
  dsimp only [vecAdd]
  have hLdel := kasuyaLapDel_diag u hm
  have hLdbar := kasuyaLapDbar_diag u hm
  dsimp only [kasuyaLapDel, kasuyaLapDbar, laplacian, vecAdd] at hLdel hLdbar
  dsimp only [vecAdd] at hcross1 hcross2
  rw [kasuyaLapDbar_diag u hm]
  cases h1 : kasuyaDel (kasuyaDelStar u) m
  cases h2 : kasuyaDel (kasuyaDbarStar u) m
  cases h3 : kasuyaDbar (kasuyaDelStar u) m
  cases h4 : kasuyaDbar (kasuyaDbarStar u) m
  cases h5 : kasuyaDelStar (kasuyaDel u) m
  cases h6 : kasuyaDelStar (kasuyaDbar u) m
  cases h7 : kasuyaDbarStar (kasuyaDel u) m
  cases h8 : kasuyaDbarStar (kasuyaDbar u) m
  rw [h1, h5] at hLdel; rw [h4, h8] at hLdbar
  rw [h2, h7] at hcross1; rw [h3, h6] at hcross2
  dsimp only [ziAdd, ziSmul, ziZero] at hLdel hLdbar hcross1 hcross2 ⊢
  have l1 := congrArg Prod.fst hLdel; have l2 := congrArg Prod.snd hLdel
  have d1 := congrArg Prod.fst hLdbar; have d2 := congrArg Prod.snd hLdbar
  have c1a := congrArg Prod.fst hcross1; have c1b := congrArg Prod.snd hcross1
  have c2a := congrArg Prod.fst hcross2; have c2b := congrArg Prod.snd hcross2
  dsimp only at l1 l2 d1 d2 c1a c1b c2a c2b
  exact Prod.ext (by omega) (by omega)

private theorem part2_kasuya :
    IsFormalAdjoint 64 kasuyaDel kasuyaDelStar ∧
    IsFormalAdjoint 64 kasuyaDbar kasuyaDbarStar ∧
    (∀ u, IsZeroVec 64 (kasuyaDel (kasuyaDel u)) ∧
          IsZeroVec 64 (kasuyaDbar (kasuyaDbar u)) ∧
          IsZeroVec 64 (vecAdd (kasuyaDel (kasuyaDbar u)) (kasuyaDbar (kasuyaDel u))) ∧
          IsZeroVec 64 (kasuyaD (kasuyaD u))) ∧
    (∀ u, EqVec 64 (kasuyaLapDbar u) (kasuyaLapDel u) ∧
          EqVec 64 (kasuyaLapD u) (vecSmul 2 (kasuyaLapDbar u))) ∧
    (∀ u, IsZeroVec 64 (kasuyaLapDbar u) →
          IsZeroVec 64 (kasuyaDel u) ∧
          IsZeroVec 64 (kasuyaDelStar u) ∧
          IsZeroVec 64 (kasuyaLapDel u) ∧
          IsZeroVec 64 (kasuyaLapD u)) := by
  have hadjDel : IsFormalAdjoint 64 kasuyaDel kasuyaDelStar := applyMat64_adjoint kasuyaDelMat
  have hadjDbar : IsFormalAdjoint 64 kasuyaDbar kasuyaDbarStar := applyMat64_adjoint kasuyaDbarMat
  have hlapEq : ∀ u, EqVec 64 (kasuyaLapDbar u) (kasuyaLapDel u) ∧
      EqVec 64 (kasuyaLapD u) (vecSmul 2 (kasuyaLapDbar u)) := fun u =>
    ⟨fun m hm => by rw [kasuyaLapDbar_diag u hm, kasuyaLapDel_diag u hm],
     fun m hm => kasuyaLapD_diag u hm⟩
  refine ⟨hadjDel, hadjDbar, kasuya_bicomplex, hlapEq, fun u hu => ?_⟩
  have hdel := part1_kahler_identity 64 kasuyaDel kasuyaDelStar kasuyaDbar kasuyaDbarStar
    hadjDel hadjDbar (fun v => (hlapEq v).1) u hu
  have hlapDel : IsZeroVec 64 (kasuyaLapDel u) := fun m hm => by
    rw [← (hlapEq u).1 m hm, hu m hm]
  have hlapD : IsZeroVec 64 (kasuyaLapD u) := fun m hm => by
    rw [(hlapEq u).2 m hm]; dsimp only [vecSmul]; rw [hu m hm]; exact ziSmul_zero 2
  exact ⟨hdel.1, hdel.2, hlapDel, hlapD⟩

private theorem part3_nonkahler :
    ¬ IsZeroVec 64 (kasuyaD kasuyaStdOmega) ∧
    (∀ η, IsBidegForm 1 1 η → IsZeroVec 64 (kasuyaD η) →
          η 18 = ziZero ∧ η 36 = ziZero) ∧
    ((2 : Int) * 1 - 1 * 1 = 1 ∧ (2 : Int) + 1 > 2) := by
  refine ⟨?_, ?_, by omega, by omega⟩
  · intro h0
    have h19 := h0 19 (by omega)
    have hval : (kasuyaD kasuyaStdOmega 19).2 = -2 := by decide
    rw [h19] at hval; exact absurd hval (by decide)
  · intro η _ hD
    have h18 : η 18 = ziZero := by
      have h19 := hD 19 (by omega)
      dsimp only [kasuyaD, vecAdd] at h19
      rw [kasuyaDel_eval _ (by omega), kasuyaDbar_eval _ (by omega)] at h19
      have hb0 : hasBit 19 0 = true := by decide
      have hb3 : hasBit 19 3 = false := by decide
      have hw18 : kasuyaWeight 18 = -2 := by decide
      rw [if_pos hb0, hb3, if_neg Bool.false_ne_true, ziAdd_zero, show (19 : Nat) - 1 = 18 from rfl, hw18] at h19
      exact ziSmul_eq_zero_of_ne (by omega) h19
    have h36 : η 36 = ziZero := by
      have h37 := hD 37 (by omega)
      dsimp only [kasuyaD, vecAdd] at h37
      rw [kasuyaDel_eval _ (by omega), kasuyaDbar_eval _ (by omega)] at h37
      have hb0 : hasBit 37 0 = true := by decide
      have hb3 : hasBit 37 3 = false := by decide
      have hw36 : kasuyaWeight 36 = 2 := by decide
      rw [if_pos hb0, hb3, if_neg Bool.false_ne_true, ziAdd_zero, show (37 : Nat) - 1 = 36 from rfl, hw36] at h37
      exact ziSmul_eq_zero_of_ne (by omega) h37
    exact ⟨h18, h36⟩

private theorem kasuyaWeight_sq_div4 :
    ∀ k : Fin 64, kasuyaWeight k.1 ≠ 0 →
      (kasuyaWeight k.1 * kasuyaWeight k.1) * (4 / (kasuyaWeight k.1 * kasuyaWeight k.1)) = 4 := by
  decide

private theorem part4_ddbar_and_hodge :
    (∀ u, IsZeroVec 64 (kasuyaDel u) → (∃ v, EqVec 64 u (kasuyaDbar v)) →
          ∃ w, EqVec 64 (vecSmul 4 u) (kasuyaDel (kasuyaDbar w))) ∧
    (∀ u, IsZeroVec 64 (kasuyaDbar u) → (∃ v, EqVec 64 u (kasuyaDel v)) →
          ∃ w, EqVec 64 (vecSmul 4 u) (kasuyaDel (kasuyaDbar w))) ∧
    (∀ p q, kasuyaHodge p q = kasuyaHodge q p) ∧
    (∀ p q, p ≤ 3 → q ≤ 3 → kasuyaHodge p q = kasuyaHodge (3 - p) (3 - q)) ∧
    nSum 4 (fun p => nSum 4 (fun q => kasuyaHodge p q)) = 24 ∧
    kasuyaHodge 2 1 = 3 := by
  have hconstruct : ∀ u : Nat → Int × Int,
      (∀ m, m < 64 → (hasBit m 0 = false ∨ hasBit m 3 = false ∨ kasuyaWeight m = 0) → u m = ziZero) →
      ∃ w, EqVec 64 (vecSmul 4 u) (kasuyaDel (kasuyaDbar w)) := by
    intro u hu
    let w : Nat → Int × Int := fun b =>
      if !hasBit b 0 && !hasBit b 3 && kasuyaWeight b != 0 then
        ziSmul ((4 / (kasuyaWeight b * kasuyaWeight b)) * signPow (bidegP b)) (u (b + 9))
      else ziZero
    refine ⟨w, fun m hm => ?_⟩
    dsimp only [vecSmul]
    rw [kasuyaDel_eval _ hm]
    cases hb0 : hasBit m 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hu m hm (Or.inl hb0), ziSmul_zero]
    · simp only [↓reduceIte]
      have hm1 : m - 1 < 64 := by omega
      rw [kasuyaDbar_eval _ hm1]
      cases hb3 : hasBit m 3
      · have hb3' : hasBit (m - 1) 3 = false :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = false → hasBit (k.1 - 1) 3 = false)
            ⟨m, hm⟩ hb0 hb3
        rw [hb3']; simp only [Bool.false_eq_true, ↓reduceIte, ziSmul_zero]
        rw [hu m hm (Or.inr (Or.inl hb3)), ziSmul_zero]
      · have hb3' : hasBit (m - 1) 3 = true :=
          (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = true → hasBit (k.1 - 1) 3 = true)
            ⟨m, hm⟩ hb0 hb3
        rw [if_pos hb3']
        by_cases hwm : kasuyaWeight m = 0
        · rw [hu m hm (Or.inr (Or.inr hwm)), ziSmul_zero]
          have hw1 : kasuyaWeight (m - 1) = 0 := by
            rw [kasuyaWeight_sub1 ⟨m, hm⟩ hb0, hwm]
          rw [hw1, ziZero_smul]
        · have hb_lt : m - 1 - 8 < 64 := by omega
          have hb_cond : (!hasBit (m - 1 - 8) 0 && !hasBit (m - 1 - 8) 3) = true :=
            (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = true →
              (!hasBit (k.1 - 1 - 8) 0 && !hasBit (k.1 - 1 - 8) 3) = true) ⟨m, hm⟩ hb0 hb3
          have hadd9 : m - 1 - 8 + 9 = m :=
            (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = true →
              k.1 - 1 - 8 + 9 = k.1) ⟨m, hm⟩ hb0 hb3
          have hw_eq : kasuyaWeight (m - 1) = kasuyaWeight m ∧
                       kasuyaWeight (m - 1 - 8) = kasuyaWeight m :=
            (by decide : ∀ k : Fin 64, hasBit k.1 0 = true → hasBit k.1 3 = true →
              kasuyaWeight (k.1 - 1) = kasuyaWeight k.1 ∧
              kasuyaWeight (k.1 - 1 - 8) = kasuyaWeight k.1) ⟨m, hm⟩ hb0 hb3
          have hne_b : (kasuyaWeight (m - 1 - 8) != 0) = true := by
            rw [hw_eq.2]; exact bne_iff_ne.mpr hwm
          dsimp only [w]
          rw [if_pos (by rw [hb_cond, hne_b]; rfl), hadd9, hw_eq.1, hw_eq.2, ziSmul_smul, ziSmul_smul]
          have hdiv := kasuyaWeight_sq_div4 ⟨m, hm⟩ hwm
          have hsq := signPow_sq (bidegP (m - 1 - 8))
          have hcoeff : kasuyaWeight m *
              (signPow (bidegP (m - 1 - 8)) * kasuyaWeight m *
                (4 / (kasuyaWeight m * kasuyaWeight m) * signPow (bidegP (m - 1 - 8)))) = 4 := by
            have ha : signPow (bidegP (m - 1 - 8)) * kasuyaWeight m *
                (4 / (kasuyaWeight m * kasuyaWeight m) * signPow (bidegP (m - 1 - 8))) =
                kasuyaWeight m * (4 / (kasuyaWeight m * kasuyaWeight m)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (kasuyaWeight m),
                  Int.mul_comm (kasuyaWeight m) (4 / (kasuyaWeight m * kasuyaWeight m)),
                  Int.mul_assoc (4 / (kasuyaWeight m * kasuyaWeight m)),
                  ← Int.mul_assoc (signPow (bidegP (m - 1 - 8))),
                  Int.mul_comm (signPow (bidegP (m - 1 - 8))) (4 / (kasuyaWeight m * kasuyaWeight m)),
                  Int.mul_assoc (4 / (kasuyaWeight m * kasuyaWeight m)),
                  Int.mul_comm (kasuyaWeight m) (signPow (bidegP (m - 1 - 8))),
                  ← Int.mul_assoc (signPow (bidegP (m - 1 - 8))), hsq, Int.one_mul, Int.mul_comm]
            rw [ha, ← Int.mul_assoc, hdiv]
          rw [Int.mul_assoc (kasuyaWeight m), hcoeff]
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro u hdel ⟨v, hv⟩
    apply hconstruct u
    intro m hm hcases
    rcases hcases with hb0 | hb3 | hwm
    · have hm1 : m + 1 < 64 := (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → k.1 + 1 < 64) ⟨m, hm⟩ hb0
      have hb1 : hasBit (m + 1) 0 = true :=
        (by decide : ∀ k : Fin 64, hasBit k.1 0 = false → hasBit (k.1 + 1) 0 = true) ⟨m, hm⟩ hb0
      have h0 := hdel (m + 1) hm1
      rw [kasuyaDel_eval _ hm1, if_pos hb1] at h0
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at h0
      by_cases hwm : kasuyaWeight m = 0
      · rw [hv m hm, kasuyaDbar_eval _ hm]
        cases hb3 : hasBit m 3
        · rfl
        · simp only [↓reduceIte]
          rw [kasuyaWeight_sub8 ⟨m, hm⟩ hb3, hwm, Int.mul_zero, ziZero_smul]
      · exact ziSmul_eq_zero_of_ne hwm h0
    · rw [hv m hm, kasuyaDbar_eval _ hm, hb3]; rfl
    · rw [hv m hm, kasuyaDbar_eval _ hm]
      cases hb3 : hasBit m 3
      · rfl
      · simp only [↓reduceIte]
        rw [kasuyaWeight_sub8 ⟨m, hm⟩ hb3, hwm, Int.mul_zero, ziZero_smul]
  · intro u hdbar ⟨v, hv⟩
    apply hconstruct u
    intro m hm hcases
    rcases hcases with hb0 | hb3 | hwm
    · rw [hv m hm, kasuyaDel_eval _ hm, hb0]; rfl
    · have hm8 : m + 8 < 64 := (by decide : ∀ k : Fin 64, hasBit k.1 3 = false → k.1 + 8 < 64) ⟨m, hm⟩ hb3
      have hb8 : hasBit (m + 8) 3 = true :=
        (by decide : ∀ k : Fin 64, hasBit k.1 3 = false → hasBit (k.1 + 8) 3 = true) ⟨m, hm⟩ hb3
      have h0 := hdbar (m + 8) hm8
      rw [kasuyaDbar_eval _ hm8, if_pos hb8] at h0
      have hsub : m + 8 - 8 = m := by omega
      rw [hsub] at h0
      by_cases hwm : kasuyaWeight m = 0
      · rw [hv m hm, kasuyaDel_eval _ hm]
        cases hb0 : hasBit m 0
        · rfl
        · simp only [↓reduceIte]
          rw [kasuyaWeight_sub1 ⟨m, hm⟩ hb0, hwm, ziZero_smul]
      · have hsne : signPow (bidegP m) ≠ 0 := by
          dsimp only [signPow]; cases (bidegP m % 2 == 0) <;> omega
        have hne : signPow (bidegP m) * kasuyaWeight m ≠ 0 := fun h =>
          (Int.mul_eq_zero.mp h).elim hsne hwm
        exact ziSmul_eq_zero_of_ne hne h0
    · rw [hv m hm, kasuyaDel_eval _ hm]
      cases hb0 : hasBit m 0
      · rfl
      · simp only [↓reduceIte]
        rw [kasuyaWeight_sub1 ⟨m, hm⟩ hb0, hwm, ziZero_smul]
  · intro p q
    by_cases hp : p < 4
    · by_cases hq : q < 4
      · have : ∀ a b : Fin 4, kasuyaHodge a.1 b.1 = kasuyaHodge b.1 a.1 := by decide
        exact this ⟨p, hp⟩ ⟨q, hq⟩
      · have h0L : kasuyaHodge p q = 0 := by
          dsimp only [kasuyaHodge]
          have hle : ∀ m : Fin 64, bidegQ m.1 < 4 := by decide
          have : ∀ m, m < 64 → (if bidegP m = p ∧ bidegQ m = q ∧
              kasuyaBitWeight 1 * (if hasBit m 1 then 1 else 0) +
              kasuyaBitWeight 2 * (if hasBit m 2 then 1 else 0) +
              kasuyaBitWeight 4 * (if hasBit m 4 then 1 else 0) +
              kasuyaBitWeight 5 * (if hasBit m 5 then 1 else 0) = 0 then 1 else 0) = 0 :=
            fun m hm => if_neg (fun h => by have := hle ⟨m, hm⟩; dsimp only at this; omega)
          have hcongr : ∀ N (f : Nat → Nat), (∀ k, k < N → f k = 0) → nSum N f = 0 := by
            intro N f hf; induction N with
            | zero => rfl
            | succ n ih => dsimp only [nSum]; rw [ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf n (Nat.lt_succ_self n)]
          exact hcongr 64 _ this
        have h0R : kasuyaHodge q p = 0 := by
          dsimp only [kasuyaHodge]
          have hle : ∀ m : Fin 64, bidegP m.1 < 4 := by decide
          have : ∀ m, m < 64 → (if bidegP m = q ∧ bidegQ m = p ∧
              kasuyaBitWeight 1 * (if hasBit m 1 then 1 else 0) +
              kasuyaBitWeight 2 * (if hasBit m 2 then 1 else 0) +
              kasuyaBitWeight 4 * (if hasBit m 4 then 1 else 0) +
              kasuyaBitWeight 5 * (if hasBit m 5 then 1 else 0) = 0 then 1 else 0) = 0 :=
            fun m hm => if_neg (fun h => by have := hle ⟨m, hm⟩; dsimp only at this; omega)
          have hcongr : ∀ N (f : Nat → Nat), (∀ k, k < N → f k = 0) → nSum N f = 0 := by
            intro N f hf; induction N with
            | zero => rfl
            | succ n ih => dsimp only [nSum]; rw [ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf n (Nat.lt_succ_self n)]
          exact hcongr 64 _ this
        rw [h0L, h0R]
    · have h0L : kasuyaHodge p q = 0 := by
        dsimp only [kasuyaHodge]
        have hle : ∀ m : Fin 64, bidegP m.1 < 4 := by decide
        have hcongr : ∀ N (f : Nat → Nat), (∀ k, k < N → f k = 0) → nSum N f = 0 := by
          intro N f hf; induction N with
          | zero => rfl
          | succ n ih => dsimp only [nSum]; rw [ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf n (Nat.lt_succ_self n)]
        exact hcongr 64 _ (fun m hm => if_neg (fun h => by have := hle ⟨m, hm⟩; dsimp only at this; omega))
      have h0R : kasuyaHodge q p = 0 := by
        dsimp only [kasuyaHodge]
        have hle : ∀ m : Fin 64, bidegQ m.1 < 4 := by decide
        have hcongr : ∀ N (f : Nat → Nat), (∀ k, k < N → f k = 0) → nSum N f = 0 := by
          intro N f hf; induction N with
          | zero => rfl
          | succ n ih => dsimp only [nSum]; rw [ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf n (Nat.lt_succ_self n)]
        exact hcongr 64 _ (fun m hm => if_neg (fun h => by have := hle ⟨m, hm⟩; dsimp only at this; omega))
      rw [h0L, h0R]
  · intro p q hp hq
    have : ∀ a b : Fin 4, kasuyaHodge a.1 b.1 = kasuyaHodge (3 - a.1) (3 - b.1) := by decide
    exact this ⟨p, by omega⟩ ⟨q, by omega⟩

end Kasuya

/-! ### Section 4: Part 5 — Iwasawa 3-Fold Contrast -/

section Iwasawa

private theorem part5_iwasawa :
    IsBidegForm 1 0 iwasawaPhi3 ∧
    IsZeroVec 64 (iwasawaDbar iwasawaPhi3) ∧
    IsZeroVec 64 (iwasawaDbarStar iwasawaPhi3) ∧
    iwasawaDel iwasawaPhi3 3 = (-1, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m _ hne
    dsimp only [iwasawaPhi3]
    by_cases h4 : m = 4
    · subst h4; rcases hne with h | h <;> exact False.elim (h rfl)
    · rw [if_neg h4]
  · intro m hm
    dsimp only [iwasawaDbar, applyMat64]
    have hsingle : ziSum 64 (fun src => ziSmul (iwasawaDbarMat m src) (iwasawaPhi3 src)) =
        ziSum 64 (fun src => if src = 4 then ziSmul (iwasawaDbarMat m 4) (1, 0) else ziZero) := by
      apply ziSum_congr; intro src _
      dsimp only [iwasawaPhi3]
      by_cases h4 : src = 4
      · subst h4; rfl
      · rw [if_neg h4, if_neg h4, ziSmul_zero]
    rw [hsingle, ziSum_single (by omega)]
    have hz : iwasawaDbarMat m 4 = 0 := by
      have : ∀ k : Fin 64, iwasawaDbarMat k.1 4 = 0 := by decide
      exact this ⟨m, hm⟩
    rw [hz]; rfl
  · intro m hm
    dsimp only [iwasawaDbarStar, applyMat64T]
    have hsingle : ziSum 64 (fun src => ziSmul (iwasawaDbarMat src m) (iwasawaPhi3 src)) =
        ziSum 64 (fun src => if src = 4 then ziSmul (iwasawaDbarMat 4 m) (1, 0) else ziZero) := by
      apply ziSum_congr; intro src _
      dsimp only [iwasawaPhi3]
      by_cases h4 : src = 4
      · subst h4; rfl
      · rw [if_neg h4, if_neg h4, ziSmul_zero]
    rw [hsingle, ziSum_single (by omega)]
    have hz : iwasawaDbarMat 4 m = 0 := by
      have : ∀ k : Fin 64, iwasawaDbarMat 4 k.1 = 0 := by decide
      exact this ⟨m, hm⟩
    rw [hz]; rfl
  · dsimp only [iwasawaDel, applyMat64]
    have hsingle : ziSum 64 (fun src => ziSmul (iwasawaDelMat 3 src) (iwasawaPhi3 src)) =
        ziSum 64 (fun src => if src = 4 then ziSmul (iwasawaDelMat 3 4) (1, 0) else ziZero) := by
      apply ziSum_congr; intro src _
      dsimp only [iwasawaPhi3]
      by_cases h4 : src = 4
      · subst h4; rfl
      · rw [if_neg h4, if_neg h4, ziSmul_zero]
    rw [hsingle, ziSum_single (by omega)]
    rfl

end Iwasawa

end OMA.P_mo_394645

theorem OMA.solution : type_of% @OMA.S_mo_394645.main :=
  ⟨OMA.P_mo_394645.part1_laplacian_iff,
   OMA.P_mo_394645.part1_kahler_identity,
   OMA.P_mo_394645.part1_hodge_star_consequence,
   OMA.P_mo_394645.part1d_ddbar_metric_counterexample,
   OMA.P_mo_394645.part2_kasuya,
   OMA.P_mo_394645.part3_nonkahler,
   OMA.P_mo_394645.part4_ddbar_and_hodge,
   OMA.P_mo_394645.part5_iwasawa⟩
