import OMAStatements.S_mo_309387
import Mathlib.Tactic

namespace W24K2
open OMA.S_mo_309387

section Infra
variable {A : Type*} [CommRing A]

theorem ks_add (a b : ℕ) : (koszulSign (a + b) : A) = koszulSign a * koszulSign b := by
  unfold koszulSign
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

theorem ks_zero : (koszulSign 0 : A) = 1 := by simp [koszulSign]

theorem ks_one : (koszulSign 1 : A) = -1 := by simp [koszulSign]

theorem ks_succ (n : ℕ) : (koszulSign (n + 1) : A) = - koszulSign n := by
  rw [ks_add, ks_one]; ring

theorem ks_sq (n : ℕ) : (koszulSign n : A) * koszulSign n = 1 := by
  unfold koszulSign; split_ifs <;> simp

theorem sumMasks_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (F : (Fin (m + 1) → Bool) → M) :
    sumMasks F = sumMasks (fun S => F (Fin.snoc S false)) + sumMasks (fun S => F (Fin.snoc S true)) :=
  rfl

theorem sumMasks_zero {M : Type*} [AddCommMonoid M] : ∀ {m : ℕ},
    sumMasks (fun _ : Fin m → Bool => (0 : M)) = 0
  | 0 => rfl
  | m + 1 => by rw [sumMasks_succ, sumMasks_zero, add_zero]

theorem sumMasks_congr {M : Type*} [AddCommMonoid M] {m : ℕ} {F G : (Fin m → Bool) → M}
    (h : ∀ S, F S = G S) : sumMasks F = sumMasks G := congrArg sumMasks (funext h)

theorem sumMasks_add {M : Type*} [AddCommMonoid M] : ∀ {m : ℕ} (F G : (Fin m → Bool) → M),
    sumMasks (fun S => F S + G S) = sumMasks F + sumMasks G
  | 0, _, _ => rfl
  | m + 1, F, G => by
    rw [sumMasks_succ, sumMasks_succ F, sumMasks_succ G,
      sumMasks_add (fun S => F (Fin.snoc S false)), sumMasks_add (fun S => F (Fin.snoc S true))]
    abel

theorem sumMasks_mul : ∀ {m : ℕ} (c : A) (F : (Fin m → Bool) → A),
    sumMasks (fun S => c * F S) = c * sumMasks F
  | 0, _, _ => rfl
  | m + 1, c, F => by
    rw [sumMasks_succ, sumMasks_succ F, sumMasks_mul c (fun S => F (Fin.snoc S false)),
      sumMasks_mul c (fun S => F (Fin.snoc S true)), mul_add]

theorem sumMasks_single : ∀ {m : ℕ} (F : (Fin m → Bool) → A) (S0 : Fin m → Bool),
    (∀ S, S ≠ S0 → F S = 0) → sumMasks F = F S0
  | 0, F, S0, _ => by
    show F (fun i => Fin.elim0 i) = F S0
    congr 1; funext i; exact Fin.elim0 i
  | m + 1, F, S0, h => by
    rw [sumMasks_succ]
    have hS0 : S0 = Fin.snoc (Fin.init S0) (S0 (Fin.last m)) := (Fin.snoc_init_self S0).symm
    cases hb : S0 (Fin.last m)
    · rw [hb] at hS0
      rw [sumMasks_single (fun S => F (Fin.snoc S false)) (Fin.init S0), ← hS0]
      · rw [sumMasks_congr (G := fun _ => 0), sumMasks_zero, add_zero]
        intro S; apply h; rw [hS0]; intro he
        have := congrFun he (Fin.last m); simp at this
      · intro S hS; apply h; rw [hS0]; intro he
        exact hS (Fin.snoc_injective2 he).1
    · rw [hb] at hS0
      rw [sumMasks_single (fun S => F (Fin.snoc S true)) (Fin.init S0), ← hS0]
      · rw [sumMasks_congr (G := fun _ => 0), sumMasks_zero, zero_add]
        intro S; apply h; rw [hS0]; intro he
        have := congrFun he (Fin.last m); simp at this
      · intro S hS; apply h; rw [hS0]; intro he
        exact hS (Fin.snoc_injective2 he).1

theorem sumMasks_add_zero {M : Type*} [AddCommMonoid M] {m : ℕ} (F G : (Fin m → Bool) → M)
    (h : ∀ S, G S = 0) : sumMasks F + sumMasks G = sumMasks F := by
  rw [sumMasks_congr h, sumMasks_zero, add_zero]

variable {m : ℕ}

theorem extDeg_snoc (S : Fin m → Bool) (b : Bool) :
    extDeg (Fin.snoc S b : Fin (m + 1) → Bool) = extDeg S + (if b = true then 1 else 0) := by
  unfold extDeg; rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem signPos_snoc_cs (S : Fin m → Bool) (b : Bool) (i : Fin m) :
    signPos (Fin.snoc S b : Fin (m + 1) → Bool) (Fin.castSucc i) = signPos S i := by
  unfold signPos; rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, lt_asymm (Fin.castSucc_lt_last i)]

theorem signPos_snoc_last (S : Fin m → Bool) (b : Bool) :
    signPos (Fin.snoc S b : Fin (m + 1) → Bool) (Fin.last m) = extDeg S := by
  unfold signPos extDeg; rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.castSucc_lt_last]

theorem invCount_snoc (S T : Fin m → Bool) (b c : Bool) :
    invCount (Fin.snoc S b : Fin (m + 1) → Bool) (Fin.snoc T c) =
      invCount S T + (if b = true then extDeg T else 0) := by
  unfold invCount extDeg
  simp only [Fin.sum_univ_castSucc]
  cases b <;> simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last,
    fun i : Fin m => lt_asymm (Fin.castSucc_lt_last i)]

theorem toggle_snoc_cs (S : Fin m → Bool) (b : Bool) (i : Fin m) (v : Bool) :
    toggleMask (Fin.snoc S b : Fin (m + 1) → Bool) (Fin.castSucc i) v =
      Fin.snoc (toggleMask S i v) b := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [toggleMask, Fin.snoc_last, (Fin.castSucc_lt_last i).ne']
  · simp [toggleMask, Fin.snoc_castSucc]

theorem toggle_snoc_last (S : Fin m → Bool) (b v : Bool) :
    toggleMask (Fin.snoc S b : Fin (m + 1) → Bool) (Fin.last m) v = Fin.snoc S v := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [toggleMask, Fin.snoc_last]
  · simp [toggleMask, Fin.snoc_castSucc, (Fin.castSucc_lt_last k).ne]

theorem diff_snoc (U S : Fin m → Bool) (b c : Bool) :
    diffMask (Fin.snoc U b : Fin (m + 1) → Bool) (Fin.snoc S c) =
      Fin.snoc (diffMask U S) (b && !c) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [diffMask, Fin.snoc_last]
  · simp [diffMask, Fin.snoc_castSucc]

theorem sub_snoc (S U : Fin m → Bool) (b c : Bool) :
    (∀ i, (Fin.snoc S c : Fin (m + 1) → Bool) i = true → (Fin.snoc U b : Fin (m + 1) → Bool) i = true) ↔
      (∀ i, S i = true → U i = true) ∧ (c = true → b = true) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun hc => ?_⟩
    · have := h (Fin.castSucc i); simp only [Fin.snoc_castSucc] at this; exact this hi
    · have := h (Fin.last m); simp only [Fin.snoc_last] at this; exact this hc
  · rintro ⟨h1, h2⟩ i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Fin.snoc_last]; exact h2
    · simp only [Fin.snoc_castSucc]; exact h1 k

theorem extDeg_toggle (S : Fin m → Bool) (i : Fin m) (h : S i = false) :
    extDeg (toggleMask S i true) = extDeg S + 1 := by
  unfold extDeg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : ∑ x ∈ Finset.univ.erase i, (if toggleMask S i true x = true then 1 else 0) =
      ∑ x ∈ Finset.univ.erase i, (if S x = true then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [toggleMask, Finset.ne_of_mem_erase hx]
  rw [this]; simp [toggleMask, h]; ring

theorem extDeg_diff (U S : Fin m → Bool) (h : ∀ i, S i = true → U i = true) :
    extDeg U = extDeg S + extDeg (diffMask U S) := by
  unfold extDeg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have := h i
  cases hS : S i <;> cases hU : U i <;> simp_all [diffMask]

end Infra


section Comp
variable {A : Type*} [CommRing A]

def tw {m : ℕ} (h : (Fin m → Bool) → A) : (Fin m → Bool) → A :=
  fun S => koszulSign (extDeg S) * h S
def c0 {m : ℕ} (F : (Fin (m + 1) → Bool) → A) : (Fin m → Bool) → A := fun S => F (Fin.snoc S false)
def c1 {m : ℕ} (F : (Fin (m + 1) → Bool) → A) : (Fin m → Bool) → A := fun S => F (Fin.snoc S true)
def xr {m : ℕ} (x : Fin (m + 1) → A) : Fin m → A := fun i => x (Fin.castSucc i)

variable {m : ℕ}

theorem wedge_c0 (f g : (Fin (m + 1) → Bool) → A) (U : Fin m → Bool) :
    wedge f g (Fin.snoc U false) = wedge (c0 f) (c0 g) U := by
  unfold wedge
  rw [sumMasks_succ, sumMasks_add_zero _ _ ?_]
  · apply sumMasks_congr
    intro S
    by_cases h : ∀ i, S i = true → U i = true
    · rw [if_pos ((sub_snoc S U false false).2 ⟨h, fun h => h⟩), if_pos h, diff_snoc,
        invCount_snoc]
      simp [c0]
    · rw [if_neg (fun h' => h ((sub_snoc S U false false).1 h').1), if_neg h]
  · intro S
    rw [if_neg]
    intro h'
    have := ((sub_snoc S U false true).1 h').2 rfl
    exact absurd this (by simp)

theorem wedge_c1 (f g : (Fin (m + 1) → Bool) → A) (U : Fin m → Bool) :
    wedge f g (Fin.snoc U true) = wedge (c0 f) (c1 g) U + wedge (c1 f) (tw (c0 g)) U := by
  unfold wedge
  rw [sumMasks_succ]
  congr 1
  · apply sumMasks_congr; intro S
    by_cases h : ∀ i, S i = true → U i = true
    · rw [if_pos ((sub_snoc S U true false).2 ⟨h, fun _ => rfl⟩), if_pos h, diff_snoc,
        invCount_snoc]
      simp [c0, c1]
    · rw [if_neg (fun h' => h ((sub_snoc S U true false).1 h').1), if_neg h]
  · apply sumMasks_congr; intro S
    by_cases h : ∀ i, S i = true → U i = true
    · rw [if_pos ((sub_snoc S U true true).2 ⟨h, fun _ => rfl⟩), if_pos h, diff_snoc,
        invCount_snoc]
      simp [c0, c1, tw, ks_add]; ring
    · rw [if_neg (fun h' => h ((sub_snoc S U true true).1 h').1), if_neg h]

theorem kd_c0 (x : Fin (m + 1) → A) (f : (Fin (m + 1) → Bool) → A) (S : Fin m → Bool) :
    koszulDiff x f (Fin.snoc S false) =
      koszulDiff (xr x) (c0 f) S + koszulSign (extDeg S) * x (Fin.last m) * c1 f S := by
  unfold koszulDiff
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    simp only [Fin.snoc_castSucc, signPos_snoc_cs, toggle_snoc_cs, xr, c0]
  · simp [Fin.snoc_last, signPos_snoc_last, toggle_snoc_last, c1]

theorem kd_c1 (x : Fin (m + 1) → A) (f : (Fin (m + 1) → Bool) → A) (S : Fin m → Bool) :
    koszulDiff x f (Fin.snoc S true) = koszulDiff (xr x) (c1 f) S := by
  unfold koszulDiff
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, signPos_snoc_cs, toggle_snoc_cs, xr, c1, Fin.snoc_last]

theorem c0_wedge (f g : (Fin (m + 1) → Bool) → A) : c0 (wedge f g) = wedge (c0 f) (c0 g) :=
  funext (wedge_c0 f g)

theorem c1_wedge (f g : (Fin (m + 1) → Bool) → A) :
    c1 (wedge f g) = fun U => wedge (c0 f) (c1 g) U + wedge (c1 f) (tw (c0 g)) U :=
  funext (wedge_c1 f g)

theorem c0_kd (x : Fin (m + 1) → A) (f : (Fin (m + 1) → Bool) → A) :
    c0 (koszulDiff x f) = fun S => koszulDiff (xr x) (c0 f) S + x (Fin.last m) * tw (c1 f) S := by
  funext S; show koszulDiff x f (Fin.snoc S false) = _
  rw [kd_c0]; simp only [tw]; ring

theorem c1_kd (x : Fin (m + 1) → A) (f : (Fin (m + 1) → Bool) → A) :
    c1 (koszulDiff x f) = koszulDiff (xr x) (c1 f) := funext (kd_c1 x f)

theorem kd_add (x : Fin m → A) (f g : (Fin m → Bool) → A) :
    koszulDiff x (fun S => f S + g S) = fun S => koszulDiff x f S + koszulDiff x g S := by
  funext S; unfold koszulDiff; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring

theorem kd_smul (x : Fin m → A) (c : A) (f : (Fin m → Bool) → A) :
    koszulDiff x (fun S => c * f S) = fun S => c * koszulDiff x f S := by
  funext S; unfold koszulDiff; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring

theorem kd_zero (x : Fin m → A) : koszulDiff x (fun _ => (0 : A)) = fun _ => 0 := by
  funext S; unfold koszulDiff; simp

theorem kd_fin0 (x : Fin 0 → A) (f : (Fin 0 → Bool) → A) : koszulDiff x f = fun _ => 0 := by
  funext S; unfold koszulDiff; simp

theorem wedge_add_left (f f' g : (Fin m → Bool) → A) :
    wedge (fun S => f S + f' S) g = fun U => wedge f g U + wedge f' g U := by
  funext U; unfold wedge; rw [← sumMasks_add]; apply sumMasks_congr; intro S
  split_ifs <;> ring

theorem wedge_add_right (f g g' : (Fin m → Bool) → A) :
    wedge f (fun S => g S + g' S) = fun U => wedge f g U + wedge f g' U := by
  funext U; unfold wedge; rw [← sumMasks_add]; apply sumMasks_congr; intro S
  split_ifs <;> ring

theorem wedge_smul_left (c : A) (f g : (Fin m → Bool) → A) :
    wedge (fun S => c * f S) g = fun U => c * wedge f g U := by
  funext U; unfold wedge; rw [← sumMasks_mul]; apply sumMasks_congr; intro S
  split_ifs <;> ring

theorem wedge_smul_right (c : A) (f g : (Fin m → Bool) → A) :
    wedge f (fun S => c * g S) = fun U => c * wedge f g U := by
  funext U; unfold wedge; rw [← sumMasks_mul]; apply sumMasks_congr; intro S
  split_ifs <;> ring

theorem wedge_zero_left (g : (Fin m → Bool) → A) : wedge (fun _ => 0) g = fun _ => 0 := by
  funext U; unfold wedge
  rw [sumMasks_congr (G := fun _ => (0 : A)) (fun S => by split_ifs <;> ring), sumMasks_zero]

theorem wedge_zero_right (f : (Fin m → Bool) → A) : wedge f (fun _ => 0) = fun _ => 0 := by
  funext U; unfold wedge
  rw [sumMasks_congr (G := fun _ => (0 : A)) (fun S => by split_ifs <;> ring), sumMasks_zero]

theorem tw_tw (h : (Fin m → Bool) → A) : tw (tw h) = h := by
  funext S; simp only [tw]; rw [← mul_assoc, ks_sq, one_mul]

theorem tw_add (h k : (Fin m → Bool) → A) :
    tw (fun S => h S + k S) = fun S => tw h S + tw k S := by
  funext S; simp only [tw]; ring

theorem tw_smul (c : A) (h : (Fin m → Bool) → A) :
    tw (fun S => c * h S) = fun S => c * tw h S := by
  funext S; simp only [tw]; ring

theorem tw_zero : tw (fun _ : Fin m → Bool => (0 : A)) = fun _ => 0 := by
  funext S; simp [tw]

theorem kd_tw (x : Fin m → A) (h : (Fin m → Bool) → A) :
    koszulDiff x (tw h) = fun S => (-1) * tw (koszulDiff x h) S := by
  funext S; unfold koszulDiff; simp only [tw]; rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  split_ifs with hi
  · rw [extDeg_toggle S i hi, ks_succ]; ring
  · ring

theorem ks_split (U S : Fin m → Bool) (h : ∀ i, S i = true → U i = true) :
    (koszulSign (extDeg S) : A) = koszulSign (extDeg U) * koszulSign (extDeg (diffMask U S)) ∧
    (koszulSign (extDeg (diffMask U S)) : A) = koszulSign (extDeg U) * koszulSign (extDeg S) := by
  rw [extDeg_diff U S h, ks_add]
  have e1 := ks_sq (A := A) (extDeg S)
  have e2 := ks_sq (A := A) (extDeg (diffMask U S))
  constructor
  · linear_combination (-(koszulSign (extDeg S) : A)) * e2
  · linear_combination (-(koszulSign (extDeg (diffMask U S)) : A)) * e1

theorem homog_val {q : ℕ} {f : (Fin m → Bool) → A} (hf : isHomog q f) (S : Fin m → Bool) :
    f S = 0 ∨ extDeg S = q := by
  by_cases h : extDeg S = q
  · exact Or.inr h
  · exact Or.inl (hf S h)

theorem wedge_tw_left (a b : (Fin m → Bool) → A) (U : Fin m → Bool) :
    wedge (tw a) b U = koszulSign (extDeg U) * wedge a (tw b) U := by
  unfold wedge; rw [← sumMasks_mul]; apply sumMasks_congr; intro S
  split_ifs with h
  · simp only [tw]; rw [(ks_split U S h).1]; ring
  · ring

theorem wedge_tw_right (a b : (Fin m → Bool) → A) (q : ℕ) (ha : isHomog q a)
    (U : Fin m → Bool) :
    wedge a (tw b) U = koszulSign (extDeg U) * koszulSign q * wedge a b U := by
  unfold wedge; rw [← sumMasks_mul]; apply sumMasks_congr; intro S
  split_ifs with h
  · simp only [tw]; rw [(ks_split U S h).2]
    rcases homog_val ha S with h0 | h0
    · rw [h0]; ring
    · rw [h0]; ring
  · ring

theorem wedge_tw_homog (a b : (Fin m → Bool) → A) (p : ℕ) (ha : isHomog p a) :
    wedge (tw a) b = fun U => koszulSign p * wedge a b U := by
  funext U
  unfold wedge; rw [← sumMasks_mul]; apply sumMasks_congr; intro S
  split_ifs with h
  · simp only [tw]
    rcases homog_val ha S with h0 | h0
    · rw [h0]; ring
    · rw [h0]; ring
  · ring

theorem homog_c0 {q : ℕ} {f : (Fin (m + 1) → Bool) → A} (hf : isHomog q f) : isHomog q (c0 f) :=
  fun S hS => hf _ (by rw [extDeg_snoc]; simpa using hS)

theorem homog_c1 {q : ℕ} {f : (Fin (m + 1) → Bool) → A} (hf : isHomog (q + 1) f) :
    isHomog q (c1 f) :=
  fun S hS => hf _ (by rw [extDeg_snoc]; simp; omega)

theorem c1_zero {f : (Fin (m + 1) → Bool) → A} (hf : isHomog 0 f) : c1 f = fun _ => 0 :=
  funext fun S => hf _ (by rw [extDeg_snoc]; simp)

theorem leibnizW : ∀ {m : ℕ} (x : Fin m → A) (q : ℕ) (f g : (Fin m → Bool) → A), isHomog q f →
    koszulDiff x (wedge f g) =
      fun U => wedge (koszulDiff x f) g U + koszulSign q * wedge f (koszulDiff x g) U
  | 0, x, q, f, g, _ => by
    rw [kd_fin0, kd_fin0, kd_fin0, wedge_zero_left, wedge_zero_right]
    funext U; simp
  | m + 1, x, q, f, g, hf => by
    funext U
    obtain ⟨U', b, rfl⟩ : ∃ U' b, U = Fin.snoc U' b :=
      ⟨Fin.init U, U (Fin.last m), (Fin.snoc_init_self U).symm⟩
    have IH0 := leibnizW (xr x) q (c0 f) (c0 g) (homog_c0 hf)
    cases b
    · rw [kd_c0, wedge_c0, wedge_c0, c0_wedge, c1_wedge, c0_kd, c0_kd, IH0]
      simp only [wedge_add_left, wedge_add_right, wedge_smul_left, wedge_smul_right]
      rw [wedge_tw_left (c1 f) (c0 g) U', wedge_tw_right (c0 f) (c1 g) q (homog_c0 hf) U']
      have hq := ks_sq (A := A) q
      linear_combination (-(koszulSign (extDeg U') * x (Fin.last m) *
        wedge (c0 f) (c1 g) U')) * hq
    · have IH0' := leibnizW (xr x) q (c0 f) (c1 g) (homog_c0 hf)
      rw [kd_c1, wedge_c1, wedge_c1, c1_wedge, c0_kd, c1_kd, c1_kd, c0_kd, kd_add, IH0']
      rcases q with _ | q'
      · rw [c1_zero hf]
        simp only [kd_zero, wedge_zero_left, tw_zero, wedge_add_left, wedge_add_right,
          wedge_smul_left, wedge_smul_right, tw_add, tw_smul, tw_tw]
        ring
      · have IH1 := leibnizW (xr x) q' (c1 f) (tw (c0 g)) (homog_c1 hf)
        rw [IH1, kd_tw]
        simp only [wedge_add_left, wedge_add_right, wedge_smul_left, wedge_smul_right,
          tw_add, tw_smul, tw_tw]
        rw [wedge_tw_homog (c1 f) (c1 g) q' (homog_c1 hf), ks_succ]
        ring

end Comp


section Rest
variable {A : Type*} [CommRing A] {m : ℕ}

theorem extDeg_zero_iff (S : Fin m → Bool) : extDeg S = 0 ↔ S = emptyMask := by
  unfold extDeg
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h; funext i; have := h i (Finset.mem_univ i)
    cases hS : S i
    · rfl
    · simp [hS] at this
  · rintro rfl i _; simp [emptyMask]

theorem extDeg_empty : extDeg (emptyMask : Fin m → Bool) = 0 := (extDeg_zero_iff _).2 rfl

theorem signPos_empty (i : Fin m) : signPos (emptyMask : Fin m → Bool) i = 0 := by
  simp [signPos, emptyMask]

theorem toggle_empty_inj {i k : Fin m}
    (h : toggleMask (emptyMask : Fin m → Bool) i true = toggleMask emptyMask k true) : i = k := by
  have := congrFun h i
  by_contra hik
  simp [toggleMask, emptyMask, hik] at this

theorem kd_empty (x : Fin m → A) (f : (Fin m → Bool) → A) :
    koszulDiff x f emptyMask = ∑ i, x i * f (toggleMask emptyMask i true) := by
  unfold koszulDiff
  apply Finset.sum_congr rfl; intro i _
  simp [emptyMask, signPos_empty, ks_zero]

theorem homog_ks {p : ℕ} {h : (Fin m → Bool) → A} (hh : isHomog p h) (S : Fin m → Bool) :
    koszulSign (extDeg S) * h S = koszulSign p * h S := by
  rcases homog_val hh S with h0 | h0
  · rw [h0]; ring
  · rw [h0]

theorem zeroth_surj (x : Fin m → A) (b : Fin m → A) :
    ∃ h : (Fin m → Bool) → A, isHomog 1 h ∧ koszulDiff x h = scalarElem (∑ i, b i * x i) := by
  refine ⟨fun S => ∑ i, (if S = toggleMask emptyMask i true then b i else 0), ?_, ?_⟩
  · intro S hS
    apply Finset.sum_eq_zero; intro i _
    rw [if_neg]; rintro rfl
    apply hS; rw [extDeg_toggle _ _ rfl, extDeg_empty]
  · funext S
    by_cases hS : S = emptyMask
    · subst hS
      rw [kd_empty]
      simp only [scalarElem, if_true]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro k _ hk; rw [if_neg]; intro he; exact hk (toggle_empty_inj he).symm
      · simp
    · simp only [scalarElem, if_neg hS]
      unfold koszulDiff
      apply Finset.sum_eq_zero; intro i _
      split_ifs with hi
      · have : ∑ k, (if toggleMask S i true = toggleMask emptyMask k true then b k else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          rw [if_neg]; intro he
          have h1 := congrArg extDeg he
          rw [extDeg_toggle _ _ hi, extDeg_toggle _ _ rfl, extDeg_empty] at h1
          exact hS ((extDeg_zero_iff S).1 (by omega))
        beta_reduce; rw [this]; ring
      · rfl

theorem kd_single (x : Fin m → A) (j : Fin m) :
    koszulDiff x (basisElem (singletonMask j)) = scalarElem (x j) := by
  funext S
  by_cases hS : S = emptyMask
  · subst hS
    rw [kd_empty]
    simp only [scalarElem, if_true, basisElem]
    rw [Finset.sum_eq_single j]
    · have : toggleMask (emptyMask : Fin m → Bool) j true = singletonMask j := by
        funext k; simp [toggleMask, singletonMask, emptyMask]
      rw [if_pos this]; ring
    · intro i _ hij
      rw [if_neg]; · ring
      intro he
      have := congrFun he i
      simp [toggleMask, singletonMask, hij] at this
    · simp
  · simp only [scalarElem, if_neg hS]
    unfold koszulDiff basisElem
    apply Finset.sum_eq_zero; intro i _
    split_ifs with hi he
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, S k = true := by
        by_contra hno
        apply hS; funext k
        cases hk : S k
        · rfl
        · exact absurd ⟨k, hk⟩ hno
      have hik : k ≠ i := by intro h; rw [h, hi] at hk; exact absurd hk (by simp)
      have h1 := congrFun he k
      have h2 := congrFun he i
      simp [toggleMask, singletonMask, hik, hk] at h1 h2
      exact hik (h1.trans h2.symm)
    · ring
    · rfl

theorem kd_scalar (x : Fin m → A) (a : A) : koszulDiff x (scalarElem a) = fun _ => 0 := by
  funext S; unfold koszulDiff scalarElem
  apply Finset.sum_eq_zero; intro i _
  split_ifs with hi he
  · exfalso; have := congrFun he i; simp [toggleMask, emptyMask] at this
  · ring
  · rfl

theorem kd_homog0 (x : Fin m → A) (f : (Fin m → Bool) → A) (hf : isHomog 0 f) :
    koszulDiff x f = fun _ => 0 := by
  funext S; unfold koszulDiff
  apply Finset.sum_eq_zero; intro i _
  split_ifs with hi
  · rw [hf _ (by rw [extDeg_toggle S i hi]; omega)]; ring
  · rfl

theorem kd_homog (x : Fin m → A) (q : ℕ) (f : (Fin m → Bool) → A) (hf : isHomog (q + 1) f) :
    isHomog q (koszulDiff x f) := by
  intro S hS; unfold koszulDiff
  apply Finset.sum_eq_zero; intro i _
  split_ifs with hi
  · rw [hf _ (by rw [extDeg_toggle S i hi]; omega)]; ring
  · rfl

theorem signPos_toggle (S : Fin m → Bool) (i j : Fin m) (hi : S i = false) (hij : j ≠ i) :
    signPos (toggleMask S i true) j = signPos S j + (if i < j then 1 else 0) := by
  unfold signPos
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : ∑ k ∈ Finset.univ.erase i, (if k < j ∧ toggleMask S i true k = true then 1 else 0) =
      ∑ k ∈ Finset.univ.erase i, (if k < j ∧ S k = true then 1 else 0) := by
    apply Finset.sum_congr rfl; intro k hk
    simp [toggleMask, Finset.ne_of_mem_erase hk]
  rw [this]; simp [toggleMask, hi]; omega

theorem toggle_comm (S : Fin m → Bool) (i j : Fin m) :
    toggleMask (toggleMask S i true) j true = toggleMask (toggleMask S j true) i true := by
  funext k; simp only [toggleMask]; split_ifs <;> simp_all

theorem sum_antisymm (F : Fin m → Fin m → A) (h1 : ∀ i, F i i = 0)
    (h2 : ∀ i j, F j i = - F i j) : ∑ i, ∑ j, F i j = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (by simp) (by simp)
  · intro p _; rw [h2]; ring
  · intro p _ hp heq
    apply hp
    have : p.1 = p.2 := by
      have := congrArg Prod.fst heq; simp at this; exact this.symm
    rw [show p = (p.1, p.2) from rfl, this, h1]

theorem kd_kd (x : Fin m → A) (f : (Fin m → Bool) → A) :
    koszulDiff x (koszulDiff x f) = fun _ => 0 := by
  funext S
  unfold koszulDiff
  have key : ∀ i, (if S i = false then koszulSign (signPos S i) * x i *
      ∑ j, (if toggleMask S i true j = false then
        koszulSign (signPos (toggleMask S i true) j) * x j *
          f (toggleMask (toggleMask S i true) j true) else 0) else 0) =
      ∑ j, (if S i = false then (if toggleMask S i true j = false then
        koszulSign (signPos S i) * x i * (koszulSign (signPos (toggleMask S i true) j) * x j *
          f (toggleMask (toggleMask S i true) j true)) else 0) else 0) := by
    intro i
    split_ifs with hi
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
    · simp
  rw [Finset.sum_congr rfl (fun i _ => key i)]
  apply sum_antisymm
  · intro i; split_ifs with h1 h2 <;> try rfl
    simp [toggleMask] at h2
  · intro i j
    by_cases hij : i = j
    · subst hij; split_ifs with h1 h2 <;> simp_all [toggleMask]
    by_cases hi : S i = false
    · by_cases hj : S j = false
      · have e1 : toggleMask S i true j = false := by simp [toggleMask, Ne.symm hij, hj]
        have e2 : toggleMask S j true i = false := by simp [toggleMask, hij, hi]
        rw [if_pos hj, if_pos e2, if_pos hi, if_pos e1, toggle_comm S j i,
          signPos_toggle S j i hj hij, signPos_toggle S i j hi (Ne.symm hij), ks_add, ks_add]
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · simp [hlt, not_lt.2 hlt.le, ks_one, ks_zero]; ring
        · simp [hlt, not_lt.2 hlt.le, ks_one, ks_zero]; ring
      · have e2 : ¬ toggleMask S i true j = false := by simp [toggleMask, Ne.symm hij, hj]
        rw [if_neg hj, if_pos hi, if_neg e2]; ring
    · have e2 : ¬ toggleMask S j true i = false := by simp [toggleMask, hij, hi]
      rw [if_neg hi]
      split_ifs <;> simp_all

end Rest


section Final
variable {A : Type*} [CommRing A]

theorem qlinW {m r : ℕ} (qStar : (Fin m → ℤ) → (Fin r → ℤ))
    (hadd : ∀ v w, qStar (fun j => v j + w j) = fun a => qStar v a + qStar w a)
    (hsmul : ∀ (c : ℤ) v, qStar (fun j => c * v j) = fun a => c * qStar v a)
    (v : Fin m → ℤ) : qStar v = fun a => ∑ j, v j * qStar (charBasis j) a := by
  have key : ∀ s : Finset (Fin m), qStar (fun i => ∑ j ∈ s, v j * charBasis j i) =
      fun a => ∑ j ∈ s, v j * qStar (charBasis j) a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have := hsmul 0 v
      simp only [zero_mul] at this
      simpa using this
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [hadd (fun i => v a * charBasis a i) (fun i => ∑ j ∈ s, v j * charBasis j i), ih,
        hsmul]
  have hv : (fun i => ∑ j, v j * charBasis j i) = v := by
    funext i; simp [charBasis]
  rw [← key Finset.univ, hv]

theorem part1W {m r k : ℕ} (qStar : (Fin m → ℤ) → (Fin r → ℤ))
    (iStar : (Fin r → ℤ) → (Fin k → ℤ)) (t : Fin r → A)
    (hadd : ∀ v w, qStar (fun j => v j + w j) = fun a => qStar v a + qStar w a)
    (hsmul : ∀ (c : ℤ) v, qStar (fun j => c * v j) = fun a => c * qStar v a)
    (hex : ∀ χ : Fin r → ℤ, iStar χ = 0 ↔ ∃ v : Fin m → ℤ, qStar v = χ) :
    (∀ j : Fin m, koszulDiff (transgressionImages qStar t) (basisElem (singletonMask j)) =
        scalarElem (transgressionImages qStar t j)) ∧
      (∀ a : A, koszulDiff (transgressionImages qStar t) (scalarElem a) = 0) ∧
      (∀ χ : Fin r → ℤ, iStar χ = 0 → inIdeal (transgressionImages qStar t) (evalChar t χ)) ∧
      (∀ j : Fin m, iStar (qStar (charBasis j)) = 0) := by
  refine ⟨fun j => kd_single _ j, fun a => kd_scalar _ a, ?_, fun j => (hex _).2 ⟨_, rfl⟩⟩
  intro χ hχ
  obtain ⟨v, rfl⟩ := (hex χ).1 hχ
  refine ⟨fun j => (v j : A), ?_⟩
  rw [qlinW qStar hadd hsmul v]
  unfold evalChar transgressionImages evalChar
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro a _
  ring

theorem part4W {m : ℕ} (x : Fin m → A) (a : A) :
    (∃ f : (Fin m → Bool) → A, isHomog 1 f ∧ koszulDiff x f = scalarElem a) ↔ inIdeal x a := by
  constructor
  · rintro ⟨f, _, hf⟩
    refine ⟨fun i => f (toggleMask emptyMask i true), ?_⟩
    have := congrFun hf emptyMask
    rw [kd_empty] at this
    simp only [scalarElem, if_true] at this
    rw [← this]
    apply Finset.sum_congr rfl; intro i _; ring
  · rintro ⟨c, rfl⟩
    exact zeroth_surj x c

def glueW {m : ℕ} (k h : (Fin m → Bool) → A) : (Fin (m + 1) → Bool) → A :=
  fun U => if U (Fin.last m) = true then h (Fin.init U) else k (Fin.init U)

theorem c0_glue {m : ℕ} (k h : (Fin m → Bool) → A) : c0 (glueW k h) = k := by
  funext S; simp [c0, glueW, Fin.init_snoc, Fin.snoc_last]

theorem c1_glue {m : ℕ} (k h : (Fin m → Bool) → A) : c1 (glueW k h) = h := by
  funext S; simp [c1, glueW, Fin.init_snoc, Fin.snoc_last]

theorem ext_c {m : ℕ} {F G : (Fin (m + 1) → Bool) → A} (h0 : c0 F = c0 G) (h1 : c1 F = c1 G) :
    F = G := by
  funext U
  obtain ⟨U', b, rfl⟩ : ∃ U' b, U = Fin.snoc U' b :=
    ⟨Fin.init U, U (Fin.last m), (Fin.snoc_init_self U).symm⟩
  cases b
  · exact congrFun h0 U'
  · exact congrFun h1 U'

theorem homog_glue {m p : ℕ} {k h : (Fin m → Bool) → A} (hk : isHomog (p + 1) k)
    (hh : isHomog p h) : isHomog (p + 1) (glueW k h) := by
  intro U hU
  obtain ⟨U', b, rfl⟩ : ∃ U' b, U = Fin.snoc U' b :=
    ⟨Fin.init U, U (Fin.last m), (Fin.snoc_init_self U).symm⟩
  rw [extDeg_snoc] at hU
  cases b
  · show c0 (glueW k h) U' = 0
    rw [c0_glue]; exact hk _ (by simpa using hU)
  · show c1 (glueW k h) U' = 0
    rw [c1_glue]; exact hh _ (by simp at hU; omega)

theorem castLT_cs {m : ℕ} (j : Fin m) (h : j.val < m + 1) : Fin.castLT j h = Fin.castSucc j :=
  Fin.ext rfl

theorem regular_xr {m : ℕ} (x : Fin (m + 1) → A) (hx : isRegularSeq x) : isRegularSeq (xr x) :=
  fun k a h => hx (Fin.castSucc k) a h

theorem acyclicW : ∀ {m : ℕ} (x : Fin m → A), isRegularSeq x →
    ∀ (q : ℕ) (f : (Fin m → Bool) → A), isHomog (q + 1) f → koszulDiff x f = 0 →
      ∃ g : (Fin m → Bool) → A, isHomog (q + 2) g ∧ koszulDiff x g = f
  | 0, x, _, q, f, hf, _ => by
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    rw [kd_fin0]; funext S
    symm; apply hf
    unfold extDeg; simp
  | m + 1, x, hx, q, f, hf, hd => by
    have hxr := regular_xr x hx
    have hd1 : koszulDiff (xr x) (c1 f) = fun _ => 0 := by
      funext S; rw [← kd_c1]; exact congrFun hd _
    have hd0 : ∀ S, koszulDiff (xr x) (c0 f) S +
        koszulSign (extDeg S) * x (Fin.last m) * c1 f S = 0 := by
      intro S; rw [← kd_c0]; exact congrFun hd _
    have hf0 : isHomog (q + 1) (c0 f) := homog_c0 hf
    have hf1 : isHomog q (c1 f) := homog_c1 hf
    -- find h with d h = c1 f, h homog (q+1)
    obtain ⟨h, hh, hdh⟩ : ∃ h : (Fin m → Bool) → A, isHomog (q + 1) h ∧
        koszulDiff (xr x) h = c1 f := by
      rcases q with _ | q'
      · -- degree zero
        have hz : ∀ S, S ≠ emptyMask → c1 f S = 0 := by
          intro S hS; apply hf1; intro h0; exact hS ((extDeg_zero_iff S).1 h0)
        have e0 := hd0 emptyMask
        rw [kd_empty, extDeg_empty, ks_zero, one_mul] at e0
        obtain ⟨b, hb⟩ := hx (Fin.last m) (c1 f emptyMask)
          ⟨fun j => - c0 f (toggleMask emptyMask j true), by
            rw [eq_neg_of_add_eq_zero_right e0, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro j _; simp only [xr, castLT_cs]; ring⟩
        obtain ⟨h, hh, hdh⟩ := zeroth_surj (xr x) b
        refine ⟨h, hh, ?_⟩
        rw [hdh]; funext S
        by_cases hS : S = emptyMask
        · subst hS; simp only [scalarElem, if_true]; rw [hb]; rfl
        · simp only [scalarElem, if_neg hS]; rw [hz S hS]
      · exact acyclicW (xr x) hxr q' (c1 f) hf1 hd1
    -- e := c0 f + s * x_last * h
    let e : (Fin m → Bool) → A := fun S => c0 f S + koszulSign q * x (Fin.last m) * h S
    have he : isHomog (q + 1) e := by
      intro S hS; simp only [e]; rw [hf0 S hS, hh S hS]; ring
    have hde : koszulDiff (xr x) e = 0 := by
      have : e = fun S => c0 f S + (koszulSign q * x (Fin.last m)) * h S := rfl
      rw [this, kd_add, kd_smul, hdh]
      funext S
      have h1 := hd0 S
      have h2 := homog_ks hf1 S
      show koszulDiff (xr x) (c0 f) S + koszulSign q * x (Fin.last m) * c1 f S = 0
      linear_combination h1 - x (Fin.last m) * h2
    obtain ⟨k, hk, hdk⟩ := acyclicW (xr x) hxr q e he hde
    refine ⟨glueW k h, homog_glue hk hh, ?_⟩
    apply ext_c
    · rw [c0_kd, c0_glue, c1_glue, hdk]
      funext S
      simp only [e, tw]
      rw [homog_ks hh S, ks_succ]; ring
    · rw [c1_kd, c1_glue, hdh]

theorem wedge_basis {m : ℕ} (j : Fin m) (T : Fin m → Bool) (hT : T j = false) :
    wedge (basisElem (singletonMask j)) (basisElem T) =
      fun U => (koszulSign (signPos T j) : A) * basisElem (toggleMask T j true) U := by
  funext U
  unfold wedge
  rw [sumMasks_single _ (singletonMask j)]
  · have hinv : invCount (singletonMask j) T = signPos T j := by
      unfold invCount signPos singletonMask
      rw [Finset.sum_eq_single j]
      · apply Finset.sum_congr rfl; intro k _
        simp only [decide_true]
        by_cases h1 : k < j <;> by_cases h2 : T k = true <;> simp [h1, h2]
      · intro i _ hij; simp [hij]
      · simp
    have hdiff : diffMask (toggleMask T j true) (singletonMask j) = T := by
      funext k; by_cases hk : k = j
      · subst hk; simp [diffMask, toggleMask, singletonMask, hT]
      · simp [diffMask, toggleMask, singletonMask, hk]
    by_cases hU : U = toggleMask T j true
    · subst hU
      rw [if_pos, hdiff, hinv]
      · simp [basisElem]
      · intro i hi; simp [singletonMask] at hi; subst hi; simp [toggleMask]
    · simp only [basisElem, if_neg hU, mul_zero]
      by_cases h1 : ∀ i, singletonMask j i = true → U i = true
      · by_cases h3 : diffMask U (singletonMask j) = T
        · exfalso; apply hU
          funext k; by_cases hk : k = j
          · subst hk; simp [toggleMask]; exact h1 k (by simp [singletonMask])
          · have := congrFun h3 k
            simp [diffMask, singletonMask, hk] at this
            simp [toggleMask, hk, this]
        · rw [if_pos h1, if_neg h3]; ring
      · rw [if_neg h1]
  · intro S hS; simp [basisElem, hS]

theorem homog_single {m : ℕ} (j : Fin m) : isHomog 1 (basisElem (singletonMask j) : _ → A) := by
  intro S hS
  simp only [basisElem]
  rw [if_neg]; rintro rfl
  apply hS
  have : singletonMask j = toggleMask (emptyMask : Fin m → Bool) j true := by
    funext k; simp [toggleMask, singletonMask, emptyMask]
  rw [this, extDeg_toggle _ _ rfl, extDeg_empty]

theorem basis_empty_eq {m : ℕ} : (basisElem (emptyMask : Fin m → Bool) : _ → A) = scalarElem 1 := by
  funext S; simp [basisElem, scalarElem]

theorem uniqW {m : ℕ} (x : Fin m → A) (D : ((Fin m → Bool) → A) → ((Fin m → Bool) → A))
    (hadd : ∀ f g, D (fun S => f S + g S) = fun S => D f S + D g S)
    (hsmul : ∀ (a : A) f, D (fun S => a * f S) = fun S => a * D f S)
    (h0 : D (basisElem emptyMask) = 0)
    (h1 : ∀ j : Fin m, D (basisElem (singletonMask j)) = scalarElem (x j))
    (hL : ∀ (q : ℕ) (f g : (Fin m → Bool) → A), isHomog q f →
        D (wedge f g) = fun U => wedge (D f) g U + koszulSign q * wedge f (D g) U) :
    ∀ f, D f = koszulDiff x f := by
  have hbasis : ∀ n (S : Fin m → Bool), extDeg S = n →
      D (basisElem S) = koszulDiff x (basisElem S) := by
    intro n
    induction n with
    | zero =>
      intro S hS
      rw [(extDeg_zero_iff S).1 hS, h0, basis_empty_eq, kd_scalar]; rfl
    | succ n ih =>
      intro S hS
      obtain ⟨j, hj⟩ : ∃ j, S j = true := by
        by_contra hno
        have : S = emptyMask := by
          funext k; cases hk : S k
          · rfl
          · exact absurd ⟨k, hk⟩ hno
        rw [this, extDeg_empty] at hS; omega
      let T := toggleMask S j false
      have hTj : T j = false := by simp [T, toggleMask]
      have hST : toggleMask T j true = S := by
        funext k; by_cases hk : k = j
        · subst hk; simp [T, toggleMask, hj]
        · simp [T, toggleMask, hk]
      have hTdeg : extDeg T = n := by
        have := extDeg_toggle T j hTj; rw [hST] at this; omega
      have hw := wedge_basis (A := A) j T hTj
      have hS' : basisElem S = fun U => (koszulSign (signPos T j) : A) *
          wedge (basisElem (singletonMask j)) (basisElem T) U := by
        rw [hw, hST]; funext U; rw [← mul_assoc, ks_sq, one_mul]
      rw [hS', hsmul, kd_smul, hL 1 _ _ (homog_single j), leibnizW x 1 _ _ (homog_single j),
        h1, kd_single, ih T hTdeg]
  have hsum : ∀ (E : ((Fin m → Bool) → A) → ((Fin m → Bool) → A)),
      (∀ f g, E (fun S => f S + g S) = fun S => E f S + E g S) →
      (∀ (a : A) f, E (fun S => a * f S) = fun S => a * E f S) →
      ∀ (f : (Fin m → Bool) → A) (s : Finset (Fin m → Bool)),
        E (fun U => ∑ S ∈ s, f S * basisElem S U) = fun U => ∑ S ∈ s, f S * E (basisElem S) U := by
    intro E eadd esmul f s
    induction s using Finset.induction_on with
    | empty =>
      have := esmul 0 (fun _ => 0)
      simp only [zero_mul] at this
      simpa using this
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [eadd (fun U => f a * basisElem a U), esmul, ih]
  intro f
  have hf : f = fun U => ∑ S, f S * basisElem S U := by
    funext U; simp [basisElem]
  rw [hf, hsum D hadd hsmul, hsum (koszulDiff x) (kd_add x) (kd_smul x)]
  funext U
  apply Finset.sum_congr rfl; intro S _
  rw [hbasis _ S rfl]

end Final

end W24K2

theorem OMA.solution : type_of% @OMA.S_mo_309387.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ m r k qStar iStar t hadd hsmul hex
    exact W24K2.part1W qStar iStar t hadd hsmul hex
  · intro A _ m x f
    exact ⟨fun hf => W24K2.kd_homog0 x f hf, fun q hf => W24K2.kd_homog x q f hf,
      W24K2.kd_kd x f⟩
  · intro A _ m x
    exact ⟨fun q f g hf => W24K2.leibnizW x q f g hf,
      fun D hadd hsmul h0 h1 hL => W24K2.uniqW x D hadd hsmul h0 h1 hL⟩
  · intro A _ m x a
    exact W24K2.part4W x a
  · intro A _ m x hx q f hf hd
    exact W24K2.acyclicW x hx q f hf hd
