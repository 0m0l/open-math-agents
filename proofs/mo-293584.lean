import OMAStatements.S_mo_293584
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OMA

open scoped BigOperators
open OMA.S_mo_293584

section Helpers

variable {R : Type} [CommRing R]

/-! ### 1. Multi-Index and Box Arithmetic -/

private lemma mem_leBox {n : ℕ} {α β : Fin n → ℕ} :
    β ∈ leBox α ↔ ∀ i : Fin n, β i ≤ α i := by
  simp only [leBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

private lemma mem_degBox {m d : ℕ} {β : Fin m → ℕ} :
    β ∈ degBox m d ↔ ∀ j : Fin m, β j ≤ d := by
  simp only [degBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

private lemma mdeg_zero {n : ℕ} : mdeg (0 : Fin n → ℕ) = 0 := by
  simp [mdeg]

private lemma mdeg_eq_zero_iff {n : ℕ} {α : Fin n → ℕ} : mdeg α = 0 ↔ α = 0 := by
  constructor
  · intro h
    funext i
    have hi : α i = 0 := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
    exact hi
  · rintro rfl; exact mdeg_zero

private lemma mdeg_unitIdx {n : ℕ} (i : Fin n) : mdeg (unitIdx i) = 1 := by
  unfold mdeg unitIdx
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma mdeg_sub_add {n : ℕ} {α β : Fin n → ℕ} (h : ∀ i, β i ≤ α i) :
    mdeg (α - β) + mdeg β = mdeg α := by
  unfold mdeg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (h i))

private lemma mdeg_le_of_leBox {n : ℕ} {α β : Fin n → ℕ} (h : β ∈ leBox α) :
    mdeg β ≤ mdeg α :=
  Finset.sum_le_sum (fun i _ => mem_leBox.mp h i)

private lemma mem_degBox_of_mdeg_le {m d : ℕ} {β : Fin m → ℕ} (h : mdeg β ≤ d) :
    β ∈ degBox m d := by
  rw [mem_degBox]
  intro j
  have h1 : β j ≤ mdeg β :=
    Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact le_trans h1 h

private lemma mdeg_eq_one_iff {n : ℕ} {α : Fin n → ℕ} :
    mdeg α = 1 ↔ ∃ i : Fin n, α = unitIdx i := by
  constructor
  · intro h
    have hex : ∃ i : Fin n, α i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : α = 0 := funext hall
      rw [h0, mdeg_zero] at h
      omega
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hsum : α i + ∑ j ∈ Finset.univ.erase i, α j = 1 := by
      rw [← h]; unfold mdeg
      exact (Finset.add_sum_erase Finset.univ α (Finset.mem_univ i))
    have hai : α i = 1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i, α j = 0 := by omega
    funext j
    by_cases hj : j = i
    · subst hj; simp [unitIdx, hai]
    · simp only [unitIdx, hj, ite_false]
      exact Finset.sum_eq_zero_iff.mp hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  · rintro ⟨i, rfl⟩; exact mdeg_unitIdx i

private lemma unitIdx_ne_zero {n : ℕ} (i : Fin n) : unitIdx i ≠ (0 : Fin n → ℕ) := by
  intro h
  have := congrFun h i
  simp [unitIdx] at this

/-! ### 2. Commutative Ring Laws for `fpsMul`, `fpsOne`, `fpsPow`, `fpsMonomial` -/

private lemma fpsMul_zero_left {n : ℕ} (G : FPS R n) : fpsMul 0 G = 0 := by
  funext α; simp [fpsMul]

private lemma fpsMul_zero_right {n : ℕ} (F : FPS R n) : fpsMul F 0 = 0 := by
  funext α; simp [fpsMul]

private lemma fpsMul_one_left {n : ℕ} (G : FPS R n) : fpsMul fpsOne G = G := by
  funext α
  unfold fpsMul fpsOne
  rw [Finset.sum_eq_single 0]
  · have hsub : α - 0 = α := funext (fun i => Nat.sub_zero _)
    simp [hsub]
  · intro β _ hβ; simp [hβ]
  · intro h0; exact False.elim (h0 (mem_leBox.mpr (fun _ => Nat.zero_le _)))

private lemma fpsMul_comm {n : ℕ} (F G : FPS R n) : fpsMul F G = fpsMul G F := by
  funext α
  unfold fpsMul
  refine Finset.sum_nbij (fun β => α - β) ?_ ?_ ?_ ?_
  · intro β hβ; exact mem_leBox.mpr (fun i => Nat.sub_le (α i) (β i))
  · intro β₁ hβ₁ β₂ hβ₂ heq
    funext i
    have h1 := mem_leBox.mp hβ₁ i
    have h2 := mem_leBox.mp hβ₂ i
    have h3 : α i - β₁ i = α i - β₂ i := congrFun heq i
    omega
  · intro γ hγ
    refine ⟨α - γ, mem_leBox.mpr (fun i => Nat.sub_le _ _), ?_⟩
    funext i
    have h1 := mem_leBox.mp hγ i
    simp only [Pi.sub_apply]; omega
  · intro β hβ
    have hsub : α - (α - β) = β := by
      funext i; have := mem_leBox.mp hβ i; simp only [Pi.sub_apply]; omega
    rw [hsub, mul_comm]

private lemma fpsMul_one_right {n : ℕ} (F : FPS R n) : fpsMul F fpsOne = F := by
  rw [fpsMul_comm, fpsMul_one_left]

private lemma fpsMul_add_left {n : ℕ} (F₁ F₂ G : FPS R n) :
    fpsMul (F₁ + F₂) G = fpsMul F₁ G + fpsMul F₂ G := by
  funext α
  simp only [fpsMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma fpsMul_add_right {n : ℕ} (F G₁ G₂ : FPS R n) :
    fpsMul F (G₁ + G₂) = fpsMul F G₁ + fpsMul F G₂ := by
  rw [fpsMul_comm, fpsMul_add_left, fpsMul_comm G₁, fpsMul_comm G₂]

private lemma fpsMul_smul_left {n : ℕ} (c : R) (F G : FPS R n) :
    fpsMul (c • F) G = c • fpsMul F G := by
  funext α
  simp only [fpsMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma fpsMul_smul_right {n : ℕ} (c : R) (F G : FPS R n) :
    fpsMul F (c • G) = c • fpsMul F G := by
  rw [fpsMul_comm, fpsMul_smul_left, fpsMul_comm]

private lemma fpsMul_assoc {n : ℕ} (F G H : FPS R n) :
    fpsMul (fpsMul F G) H = fpsMul F (fpsMul G H) := by
  funext α
  simp only [fpsMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij
    (fun p : Σ _ : Fin n → ℕ, Fin n → ℕ => (⟨p.2, p.1 - p.2⟩ : Σ _ : Fin n → ℕ, Fin n → ℕ))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, mem_leBox] at hp ⊢
    exact ⟨fun i => le_trans (hp.2 i) (hp.1 i), fun i => Nat.sub_le_sub_right (hp.1 i) (p.2 i)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    cases p₁ with | mk b₁ c₁ =>
    cases p₂ with | mk b₂ c₂ =>
    simp only [Finset.mem_coe, Finset.mem_sigma, mem_leBox] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hsub⟩
    congr 1
    funext i
    have h1 := hp₁.2 i
    have h2 := hp₂.2 i
    have h3 : b₁ i - c₁ i = b₂ i - c₁ i := congrFun hsub i
    omega
  · intro q hq
    cases q with | mk a₁ a₂ =>
    simp only [Finset.mem_coe, Finset.mem_sigma, mem_leBox] at hq
    refine ⟨⟨a₁ + a₂, a₁⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, mem_leBox]
      exact ⟨fun i => by have h2 := hq.2 i; have h1 := hq.1 i; simp only [Pi.add_apply, Pi.sub_apply] at h2 ⊢; omega,
             fun i => Nat.le_add_right _ _⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      refine ⟨trivial, ?_⟩
      funext i; simp only [Pi.add_apply, Pi.sub_apply]; omega
  · intro p hp
    simp only [Finset.mem_sigma, mem_leBox] at hp
    have hsub : α - p.2 - (p.1 - p.2) = α - p.1 := by
      funext i; have := hp.1 i; have := hp.2 i; simp only [Pi.sub_apply]; omega
    rw [hsub, mul_assoc]

private lemma fpsPow_zero {n : ℕ} (F : FPS R n) : fpsPow F 0 = fpsOne := rfl

private lemma fpsPow_one {n : ℕ} (F : FPS R n) : fpsPow F 1 = F :=
  fpsMul_one_left F

private lemma fpsPow_add {n : ℕ} (F : FPS R n) (k l : ℕ) :
    fpsPow F (k + l) = fpsMul (fpsPow F k) (fpsPow F l) := by
  induction l with
  | zero => simp [fpsPow, fpsMul_one_right]
  | succ l ih =>
    rw [← Nat.add_assoc, fpsPow, ih, fpsPow, fpsMul_assoc]

private lemma fpsPow_mul {n : ℕ} (F : FPS R n) (k l : ℕ) :
    fpsPow F (k * l) = fpsPow (fpsPow F k) l := by
  induction l with
  | zero => simp [fpsPow]
  | succ l ih =>
    rw [Nat.mul_succ, fpsPow_add, ih, fpsPow]

private lemma fpsPow_smul {n : ℕ} (c : R) (F : FPS R n) (k : ℕ) :
    fpsPow (c • F) k = (c ^ k) • fpsPow F k := by
  induction k with
  | zero =>
    funext α; simp [fpsPow, fpsOne]
  | succ k ih =>
    rw [fpsPow, ih, fpsMul_smul_left, fpsMul_smul_right, fpsPow]
    funext α; simp only [Pi.smul_apply, smul_eq_mul, pow_succ]; ring

private lemma fpsPow_eq_zero_of_lt {n : ℕ} {F : FPS R n} (hF0 : F 0 = 0) :
    ∀ (k : ℕ) {α : Fin n → ℕ}, mdeg α < k → fpsPow F k α = 0
  | 0, _, h => by omega
  | k + 1, α, h => by
    unfold fpsPow fpsMul
    refine Finset.sum_eq_zero (fun β hβ => ?_)
    by_cases hsub : α - β = 0
    · rw [hsub, hF0, mul_zero]
    · have hpos : 0 < mdeg (α - β) := Nat.pos_of_ne_zero (fun h0 => hsub (mdeg_eq_zero_iff.mp h0))
      have hsum := mdeg_sub_add (mem_leBox.mp hβ)
      have hlt : mdeg β < k := by omega
      rw [fpsPow_eq_zero_of_lt hF0 k hlt, zero_mul]

private lemma fpsMul_eq_zero_of_lt {n : ℕ} {F G : FPS R n} {a b : ℕ}
    (hF : ∀ α, mdeg α < a → F α = 0) (hG : ∀ α, mdeg α < b → G α = 0)
    {α : Fin n → ℕ} (hα : mdeg α < a + b) : fpsMul F G α = 0 := by
  unfold fpsMul
  refine Finset.sum_eq_zero (fun β hβ => ?_)
  have hsum := mdeg_sub_add (mem_leBox.mp hβ)
  by_cases h1 : mdeg β < a
  · rw [hF β h1, zero_mul]
  · have h2 : mdeg (α - β) < b := by omega
    rw [hG (α - β) h2, mul_zero]

private lemma foldl_fpsMul_shift {n : ℕ} {ι : Type} (l : List ι) (f : ι → FPS R n) (acc : FPS R n) :
    l.foldl (fun a j => fpsMul a (f j)) acc =
      fpsMul acc (l.foldl (fun a j => fpsMul a (f j)) fpsOne) := by
  induction l generalizing acc with
  | nil => simp [fpsMul_one_right]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (fpsMul acc (f x)), ih (fpsMul fpsOne (f x)), fpsMul_one_left, fpsMul_assoc]

private lemma foldl_fpsMul_mul {n : ℕ} {ι : Type} (l : List ι) (f g : ι → FPS R n) :
    l.foldl (fun a j => fpsMul a (fpsMul (f j) (g j))) fpsOne =
      fpsMul (l.foldl (fun a j => fpsMul a (f j)) fpsOne)
             (l.foldl (fun a j => fpsMul a (g j)) fpsOne) := by
  induction l with
  | nil => simp [fpsMul_one_left]
  | cons x xs ih =>
    simp only [List.foldl_cons, fpsMul_one_left]
    rw [foldl_fpsMul_shift xs _ (fpsMul (f x) (g x)),
        foldl_fpsMul_shift xs _ (f x),
        foldl_fpsMul_shift xs _ (g x), ih]
    rw [fpsMul_assoc, ← fpsMul_assoc (g x), fpsMul_comm (g x), fpsMul_assoc, fpsMul_assoc]

private lemma foldl_fpsMul_one {n : ℕ} {ι : Type} (l : List ι) :
    l.foldl (fun a (_ : ι) => fpsMul a (fpsOne : FPS R n)) fpsOne = fpsOne := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp only [List.foldl_cons, fpsMul_one_left, ih]

private lemma foldl_fpsMul_single {n : ℕ} {ι : Type} [DecidableEq ι] (l : List ι)
    (hl : l.Nodup) (i : ι) (hi : i ∈ l) (F : FPS R n) :
    l.foldl (fun a j => fpsMul a (if j = i then F else fpsOne)) fpsOne = F := by
  induction l with
  | nil => cases hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons]
    by_cases hxi : x = i
    · subst hxi
      rw [if_pos rfl, fpsMul_one_left, foldl_fpsMul_shift]
      have hall : ∀ y ∈ xs, (if y = x then F else fpsOne) = fpsOne := fun y hy => by
        rw [if_neg (fun (h : y = x) => hl.1 (h ▸ hy))]
      have hfold : xs.foldl (fun a j => fpsMul a (if j = x then F else fpsOne)) fpsOne = fpsOne := by
        clear ih hi
        induction xs with
        | nil => rfl
        | cons z zs ihz =>
          simp only [List.foldl_cons, hall z (List.mem_cons_self ..), fpsMul_one_left]
          exact ihz ⟨fun h => hl.1 (List.mem_cons_of_mem z h), (List.nodup_cons.mp hl.2).2⟩
            (fun y hy => hall y (List.mem_cons_of_mem z hy))
      rw [hfold, fpsMul_one_right]
    · rw [if_neg hxi, fpsMul_one_left]
      exact ih hl.2 (by rcases List.mem_cons.mp hi with rfl | h; exact (hxi rfl).elim; exact h)

private lemma fpsMonomial_zero {m n : ℕ} (G : Fin m → FPS R n) :
    fpsMonomial G 0 = fpsOne := by
  unfold fpsMonomial
  simp only [fpsPow]
  exact foldl_fpsMul_one _

private lemma fpsMonomial_add {m n : ℕ} (G : Fin m → FPS R n) (β₁ β₂ : Fin m → ℕ) :
    fpsMonomial G (β₁ + β₂) = fpsMul (fpsMonomial G β₁) (fpsMonomial G β₂) := by
  unfold fpsMonomial
  have h : (fun a (j : Fin m) => fpsMul a (fpsPow (G j) ((β₁ + β₂) j))) =
      (fun a (j : Fin m) => fpsMul a (fpsMul (fpsPow (G j) (β₁ j)) (fpsPow (G j) (β₂ j)))) := by
    funext a j; simp only [Pi.add_apply, fpsPow_add]
  rw [h]
  exact foldl_fpsMul_mul _ _ _

private lemma fpsMonomial_unitIdx {m n : ℕ} (G : Fin m → FPS R n) (i : Fin m) :
    fpsMonomial G (unitIdx i) = G i := by
  unfold fpsMonomial
  have h : (fun a (j : Fin m) => fpsMul a (fpsPow (G j) (unitIdx i j))) =
      (fun a (j : Fin m) => fpsMul a (if j = i then G i else fpsOne)) := by
    funext a j; unfold unitIdx; split_ifs with hji
    · subst hji; rw [fpsPow_one]
    · rfl
  rw [h]
  exact foldl_fpsMul_single (List.finRange m) (List.nodup_finRange m) i (List.mem_finRange i) (G i)

private lemma fpsMonomial_eq_zero_of_lt {m n : ℕ} {G : Fin m → FPS R n} (hG0 : ∀ j, G j 0 = 0)
    (β : Fin m → ℕ) {α : Fin n → ℕ} (h : mdeg α < mdeg β) : fpsMonomial G β α = 0 := by
  suffices hgen : ∀ (l : List (Fin m)) (α : Fin n → ℕ),
      mdeg α < (l.map β).sum →
      (l.foldl (fun acc j => fpsMul acc (fpsPow (G j) (β j))) fpsOne) α = 0 by
    apply hgen (List.finRange m) α
    have hsum : ((List.finRange m).map β).sum = mdeg β := by
      unfold mdeg
      have hperm : (Finset.univ : Finset (Fin m)).toList.Perm (List.finRange m) := by
        refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange m)).mpr ?_
        intro j; simp
      rw [← (hperm.map β).sum_eq]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rwa [hsum]
  intro l
  induction l with
  | nil => intro α hlt; simp at hlt
  | cons x xs ih =>
    intro α hlt
    simp only [List.map_cons, List.sum_cons, List.foldl_cons, fpsMul_one_left] at hlt ⊢
    rw [foldl_fpsMul_shift]
    exact fpsMul_eq_zero_of_lt (fun γ hγ => fpsPow_eq_zero_of_lt (hG0 x) (β x) hγ) ih hlt

private lemma fpsMonomial_var_eval {n : ℕ} (β α : Fin n → ℕ) :
    fpsMonomial (fun i : Fin n => (fpsVar i : FPS R n)) β α = if α = β then 1 else 0 := by
  have hsingle : ∀ (γ : Fin n → ℕ) (i : Fin n) (k : ℕ),
      fpsPow (fpsVar i : FPS R n) k γ = if γ = k • unitIdx i then 1 else 0 := by
    intro γ i k
    induction k generalizing γ with
    | zero =>
      simp only [fpsPow, fpsOne, zero_smul]
    | succ k ih =>
      unfold fpsPow fpsMul
      by_cases hγ : γ = (k + 1) • unitIdx i
      · subst hγ
        rw [if_pos rfl, Finset.sum_eq_single (k • unitIdx i)]
        · rw [ih, if_pos rfl, one_mul]
          have hsub : (k + 1) • unitIdx i - k • unitIdx i = unitIdx i := by
            funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitIdx]
            split_ifs <;> omega
          rw [hsub]; simp [fpsVar]
        · intro δ _ hδ
          rw [ih, if_neg hδ, zero_mul]
        · intro hmem
          exact False.elim (hmem (mem_leBox.mpr (fun j => by
            simp only [Pi.smul_apply, smul_eq_mul, unitIdx]; split_ifs <;> omega)))
      · rw [if_neg hγ]
        refine Finset.sum_eq_zero (fun δ hδ => ?_)
        rw [ih]
        split_ifs with h1
        · subst h1; rw [one_mul]; unfold fpsVar
          rw [if_neg]
          intro h2; apply hγ
          funext j
          have hle := mem_leBox.mp hδ j
          have h2j := congrFun h2 j
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitIdx] at hle h2j ⊢
          split_ifs at hle h2j ⊢ <;> omega
        · rw [zero_mul]
  have hmul_delta : ∀ (δ₁ δ₂ γ : Fin n → ℕ),
      fpsMul (fun x => if x = δ₁ then (1 : R) else 0)
             (fun x => if x = δ₂ then (1 : R) else 0) γ =
      if γ = δ₁ + δ₂ then 1 else 0 := by
    intro δ₁ δ₂ γ
    unfold fpsMul
    by_cases hγ : γ = δ₁ + δ₂
    · subst hγ; rw [if_pos rfl, Finset.sum_eq_single δ₁]
      · have hsub : δ₁ + δ₂ - δ₁ = δ₂ := by funext j; simp only [Pi.add_apply, Pi.sub_apply]; omega
        dsimp only
        rw [if_pos rfl, hsub, if_pos rfl, mul_one]
      · intro x _ hx; dsimp only; rw [if_neg hx, zero_mul]
      · intro hmem; exact False.elim (hmem (mem_leBox.mpr (fun j => Nat.le_add_right _ _)))
    · rw [if_neg hγ]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      dsimp only
      by_cases h1 : x = δ₁
      · subst h1; rw [if_pos rfl, one_mul, if_neg]
        intro h2; apply hγ
        funext j; have hle := mem_leBox.mp hx j; have h2j := congrFun h2 j
        simp only [Pi.add_apply, Pi.sub_apply] at h2j ⊢; omega
      · rw [if_neg h1, zero_mul]
  suffices hgen : ∀ (l : List (Fin n)) (α : Fin n → ℕ),
      (l.foldl (fun acc j => fpsMul acc (fpsPow (fpsVar j : FPS R n) (β j))) fpsOne) α =
      if α = (l.map (fun j => β j • unitIdx j)).sum then 1 else 0 by
    unfold fpsMonomial
    rw [hgen (List.finRange n) α]
    have hsum : ((List.finRange n).map (fun j => β j • unitIdx j)).sum = β := by
      have h1 : ((List.finRange n).map (fun j => β j • unitIdx j)).sum =
          ∑ j : Fin n, β j • unitIdx j := by
        have hperm : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
          refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)).mpr ?_
          intro j; simp
        rw [← (hperm.map (fun j => β j • unitIdx j)).sum_eq]
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [h1]; funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [unitIdx]
      · intro j _ hji; simp [unitIdx, Ne.symm hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsum]
  intro l
  induction l with
  | nil => intro α; simp [fpsOne]
  | cons x xs ih =>
    intro α
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, fpsMul_one_left]
    rw [foldl_fpsMul_shift]
    have h1 : fpsPow (fpsVar x : FPS R n) (β x) =
        fun γ => if γ = β x • unitIdx x then 1 else 0 := funext (fun γ => hsingle γ x (β x))
    have h2 : xs.foldl (fun acc j => fpsMul acc (fpsPow (fpsVar j : FPS R n) (β j))) fpsOne =
        fun γ => if γ = (xs.map (fun j => β j • unitIdx j)).sum then 1 else 0 := funext ih
    rw [h1, h2]
    exact hmul_delta _ _ α

/-! ### 3. Composition Laws for `fpsComp` -/

private lemma fpsComp_eq_sum_of_le {m n : ℕ} (F : FPS R m) {G : Fin m → FPS R n}
    (hG0 : ∀ j, G j 0 = 0) {α : Fin n → ℕ} {M : ℕ} (hM : mdeg α ≤ M) :
    fpsComp F G α = ∑ β ∈ degBox m M, F β * fpsMonomial G β α := by
  unfold fpsComp
  refine Finset.sum_subset (fun β hβ => mem_degBox.mpr (fun j => le_trans (mem_degBox.mp hβ j) hM))
    (fun β _ hnot => ?_)
  have hgt : mdeg α < mdeg β := by
    by_contra hle
    exact hnot (mem_degBox_of_mdeg_le (not_lt.mp hle))
  rw [fpsMonomial_eq_zero_of_lt hG0 β hgt, mul_zero]

private lemma fpsComp_congr_left {m n : ℕ} {F₁ F₂ : FPS R m} {G : Fin m → FPS R n}
    (hG0 : ∀ j, G j 0 = 0) {α : Fin n → ℕ}
    (h : ∀ β, mdeg β ≤ mdeg α → F₁ β = F₂ β) :
    fpsComp F₁ G α = fpsComp F₂ G α := by
  unfold fpsComp
  refine Finset.sum_congr rfl (fun β _ => ?_)
  by_cases hle : mdeg β ≤ mdeg α
  · rw [h β hle]
  · rw [fpsMonomial_eq_zero_of_lt hG0 β (not_le.mp hle), mul_zero, mul_zero]

private lemma fpsComp_zero_eval {m n : ℕ} (F : FPS R m) {G : Fin m → FPS R n}
    (hG0 : ∀ j, G j 0 = 0) : fpsComp F G 0 = F 0 := by
  unfold fpsComp
  rw [mdeg_zero, Finset.sum_eq_single 0]
  · rw [fpsMonomial_zero]; simp [fpsOne]
  · intro β _ hβ
    have hpos : 0 < mdeg β := Nat.pos_of_ne_zero (fun h0 => hβ (mdeg_eq_zero_iff.mp h0))
    rw [fpsMonomial_eq_zero_of_lt hG0 β (by rw [mdeg_zero]; exact hpos), mul_zero]
  · intro h0; exact False.elim (h0 (mem_degBox.mpr (fun _ => Nat.zero_le _)))

private lemma fpsComp_unitIdx_eval {m n : ℕ} {F : FPS R m} (hF0 : F 0 = 0)
    {G : Fin m → FPS R n} (hG0 : ∀ j, G j 0 = 0) (i : Fin n) :
    fpsComp F G (unitIdx i) = ∑ j : Fin m, F (unitIdx j) * G j (unitIdx i) := by
  unfold fpsComp
  rw [mdeg_unitIdx]
  have hsub : (Finset.univ.image (unitIdx (n := m))) ⊆ degBox m 1 := by
    intro β hβ
    rcases Finset.mem_image.mp hβ with ⟨j, _, rfl⟩
    exact mem_degBox_of_mdeg_le (by rw [mdeg_unitIdx])
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun j₁ _ j₂ _ heq => by
      by_contra hne
      have := congrFun heq j₁
      simp [unitIdx, hne] at this)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [fpsMonomial_unitIdx]
  · intro β _ hnot
    by_cases h0 : β = 0
    · rw [h0, hF0, zero_mul]
    · by_cases h1 : mdeg β = 1
      · rcases mdeg_eq_one_iff.mp h1 with ⟨j, rfl⟩
        exact False.elim (hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      · have hgt : 1 < mdeg β := by
          have hne0 : mdeg β ≠ 0 := fun h => h0 (mdeg_eq_zero_iff.mp h)
          omega
        rw [fpsMonomial_eq_zero_of_lt hG0 β (by rw [mdeg_unitIdx]; exact hgt), mul_zero]

private lemma fpsComp_zero_left {m n : ℕ} (G : Fin m → FPS R n) :
    fpsComp (0 : FPS R m) G = 0 := by
  funext α; simp [fpsComp]

private lemma fpsComp_add_left {m n : ℕ} (F₁ F₂ : FPS R m) (G : Fin m → FPS R n) :
    fpsComp (F₁ + F₂) G = fpsComp F₁ G + fpsComp F₂ G := by
  funext α; simp only [fpsComp, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma fpsComp_smul_left {m n : ℕ} (c : R) (F : FPS R m) (G : Fin m → FPS R n) :
    fpsComp (c • F) G = c • fpsComp F G := by
  funext α; simp only [fpsComp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma fpsComp_var_left {m n : ℕ} (j : Fin m) {G : Fin m → FPS R n}
    (hG0 : ∀ k, G k 0 = 0) : fpsComp (fpsVar j) G = G j := by
  funext α
  by_cases hα : α = 0
  · subst hα; rw [fpsComp_zero_eval _ hG0, hG0 j]; simp [fpsVar, Ne.symm (unitIdx_ne_zero j)]
  · have hpos : 1 ≤ mdeg α := Nat.pos_of_ne_zero (fun h => hα (mdeg_eq_zero_iff.mp h))
    unfold fpsComp
    rw [Finset.sum_eq_single (unitIdx j)]
    · rw [fpsVar, if_pos rfl, one_mul, fpsMonomial_unitIdx]
    · intro β _ hβ; simp [fpsVar, hβ]
    · intro hnot
      exact False.elim (hnot (mem_degBox_of_mdeg_le (by rw [mdeg_unitIdx]; exact hpos)))

private lemma fpsComp_var_right {n : ℕ} (F : FPS R n) :
    fpsComp F (fun i => fpsVar i) = F := by
  funext α
  unfold fpsComp
  rw [Finset.sum_eq_single α]
  · rw [fpsMonomial_var_eval, if_pos rfl, mul_one]
  · intro β _ hβ; rw [fpsMonomial_var_eval, if_neg (Ne.symm hβ), mul_zero]
  · intro hnot; exact False.elim (hnot (mem_degBox_of_mdeg_le le_rfl))

private lemma fpsComp_mul_left {m n : ℕ} (F₁ F₂ : FPS R m) {G : Fin m → FPS R n}
    (hG0 : ∀ j, G j 0 = 0) :
    fpsComp (fpsMul F₁ F₂) G = fpsMul (fpsComp F₁ G) (fpsComp F₂ G) := by
  funext α
  let M := mdeg α
  have hLHS : fpsComp (fpsMul F₁ F₂) G α =
      ∑ β ∈ degBox m M, (∑ γ ∈ leBox β, F₁ γ * F₂ (β - γ)) * fpsMonomial G β α := rfl
  have hRHS : fpsMul (fpsComp F₁ G) (fpsComp F₂ G) α =
      ∑ γ ∈ degBox m M, ∑ δ ∈ degBox m M,
        F₁ γ * F₂ δ * fpsMul (fpsMonomial G γ) (fpsMonomial G δ) α := by
    unfold fpsMul
    have h1 : ∀ x ∈ leBox α,
        fpsComp F₁ G x * fpsComp F₂ G (α - x) =
        ∑ γ ∈ degBox m M, ∑ δ ∈ degBox m M,
          F₁ γ * F₂ δ * (fpsMonomial G γ x * fpsMonomial G δ (α - x)) := by
      intro x hx
      have hx_le : mdeg x ≤ M := mdeg_le_of_leBox hx
      have hsub_le : mdeg (α - x) ≤ M := by
        have := mdeg_sub_add (mem_leBox.mp hx); omega
      rw [fpsComp_eq_sum_of_le F₁ hG0 hx_le, fpsComp_eq_sum_of_le F₂ hG0 hsub_le,
        Finset.sum_mul]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun δ _ => by ring)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    rw [← Finset.mul_sum]
  rw [hLHS, hRHS]
  simp_rw [← fpsMonomial_add, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  -- Drop pairs (γ, δ) with mdeg (γ + δ) > M (since fpsMonomial G (γ + δ) α = 0)
  have hRHS_restrict :
      (∑ p ∈ (degBox m M).sigma (fun _ => degBox m M),
        F₁ p.1 * F₂ p.2 * fpsMonomial G (p.1 + p.2) α) =
      (∑ p ∈ ((degBox m M).sigma (fun _ => degBox m M)).filter (fun p => mdeg (p.1 + p.2) ≤ M),
        F₁ p.1 * F₂ p.2 * fpsMonomial G (p.1 + p.2) α) := by
    refine (Finset.sum_filter_of_ne (fun p _ hne => ?_)).symm
    by_contra hgt
    exact hne (by rw [fpsMonomial_eq_zero_of_lt hG0 (p.1 + p.2) (not_le.mp hgt), mul_zero])
  have hLHS_restrict :
      (∑ p ∈ (degBox m M).sigma (fun β => leBox β),
        F₁ p.2 * F₂ (p.1 - p.2) * fpsMonomial G p.1 α) =
      (∑ p ∈ ((degBox m M).sigma (fun β => leBox β)).filter (fun p => mdeg p.1 ≤ M),
        F₁ p.2 * F₂ (p.1 - p.2) * fpsMonomial G p.1 α) := by
    refine (Finset.sum_filter_of_ne (fun p _ hne => ?_)).symm
    by_contra hgt
    exact hne (by rw [fpsMonomial_eq_zero_of_lt hG0 p.1 (not_le.mp hgt), mul_zero])
  rw [hLHS_restrict, hRHS_restrict]
  refine Finset.sum_nbij
    (fun p : Σ _ : Fin m → ℕ, Fin m → ℕ => (⟨p.2, p.1 - p.2⟩ : Σ _ : Fin m → ℕ, Fin m → ℕ))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_sigma, mem_degBox, mem_leBox] at hp ⊢
    have hadd : p.2 + (p.1 - p.2) = p.1 := by
      funext j; have := hp.1.2 j; simp only [Pi.add_apply, Pi.sub_apply]; omega
    exact ⟨⟨fun j => le_trans (hp.1.2 j) (hp.1.1 j),
            fun j => le_trans (Nat.sub_le _ _) (hp.1.1 j)⟩, by rw [hadd]; exact hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    cases p₁ with | mk b₁ c₁ =>
    cases p₂ with | mk b₂ c₂ =>
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, mem_leBox] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hsub⟩
    congr 1; funext j
    have h1 := hp₁.1.2 j; have h2 := hp₂.1.2 j
    have h3 : b₁ j - c₁ j = b₂ j - c₁ j := congrFun hsub j
    omega
  · intro q hq
    cases q with | mk a₁ a₂ =>
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at hq
    refine ⟨⟨a₁ + a₂, a₁⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, mem_leBox]
      exact ⟨⟨mem_degBox_of_mdeg_le hq.2, fun j => Nat.le_add_right _ _⟩, hq.2⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      refine ⟨trivial, ?_⟩
      funext j; simp only [Pi.add_apply, Pi.sub_apply]; omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_sigma, mem_leBox] at hp
    have hadd : p.2 + (p.1 - p.2) = p.1 := by
      funext j; have := hp.1.2 j; simp only [Pi.add_apply, Pi.sub_apply]; omega
    rw [hadd]

private lemma fpsComp_one_left {m n : ℕ} {G : Fin m → FPS R n} (_hG0 : ∀ j, G j 0 = 0) :
    fpsComp (fpsOne : FPS R m) G = fpsOne := by
  funext α
  unfold fpsComp fpsOne
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl, one_mul, fpsMonomial_zero]; rfl
  · intro β _ hβ; rw [if_neg hβ, zero_mul]
  · intro h0; exact False.elim (h0 (mem_degBox.mpr (fun _ => Nat.zero_le _)))

private lemma fpsComp_pow_left {m n : ℕ} (F : FPS R m) {G : Fin m → FPS R n}
    (hG0 : ∀ j, G j 0 = 0) (k : ℕ) :
    fpsComp (fpsPow F k) G = fpsPow (fpsComp F G) k := by
  induction k with
  | zero => exact fpsComp_one_left hG0
  | succ k ih => rw [fpsPow, fpsComp_mul_left _ _ hG0, ih, fpsPow]

private lemma fpsComp_monomial_left {k m n : ℕ} (G : Fin k → FPS R m)
    {H : Fin m → FPS R n} (hH0 : ∀ j, H j 0 = 0) (β : Fin k → ℕ) :
    fpsComp (fpsMonomial G β) H = fpsMonomial (fun i => fpsComp (G i) H) β := by
  unfold fpsMonomial
  suffices hgen : ∀ (l : List (Fin k)),
      fpsComp (l.foldl (fun acc i => fpsMul acc (fpsPow (G i) (β i))) fpsOne) H =
      l.foldl (fun acc i => fpsMul acc (fpsPow (fpsComp (G i) H) (β i))) fpsOne from
    hgen (List.finRange k)
  intro l
  induction l with
  | nil => exact fpsComp_one_left hH0
  | cons x xs ih =>
    simp only [List.foldl_cons, fpsMul_one_left]
    rw [foldl_fpsMul_shift (acc := fpsPow (G x) (β x)),
      foldl_fpsMul_shift (acc := fpsPow (fpsComp (G x) H) (β x)),
      fpsComp_mul_left _ _ hH0, fpsComp_pow_left _ hH0, ih]

private lemma fpsComp_sum_left {ι : Type} {m n : ℕ} (s : Finset ι) (F : ι → FPS R m)
    (G : Fin m → FPS R n) :
    fpsComp (∑ i ∈ s, F i) G = ∑ i ∈ s, fpsComp (F i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fpsComp_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fpsComp_add_left, ih, Finset.sum_insert ha]

private lemma fpsComp_assoc {k m n : ℕ} (F : FPS R k) {G : Fin k → FPS R m}
    {H : Fin m → FPS R n} (hG0 : ∀ i, G i 0 = 0) (hH0 : ∀ j, H j 0 = 0) :
    fpsComp (fpsComp F G) H = fpsComp F (fun i => fpsComp (G i) H) := by
  funext α
  let M := mdeg α
  let P : FPS R m := ∑ β ∈ degBox k M, F β • fpsMonomial G β
  have hagree : ∀ γ : Fin m → ℕ, mdeg γ ≤ M → fpsComp F G γ = P γ := by
    intro γ hγ
    rw [fpsComp_eq_sum_of_le F hG0 hγ]
    simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [fpsComp_congr_left hH0 hagree]
  have hPcomp : fpsComp P H = ∑ β ∈ degBox k M, F β • fpsMonomial (fun i => fpsComp (G i) H) β := by
    simp only [P, fpsComp_sum_left]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [fpsComp_smul_left, fpsComp_monomial_left G hH0 β]
  rw [hPcomp]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-! ### 4. Perturbation Lemmas for `leftComp` and `rightComp` -/

private lemma leftComp_eq_sum {n : ℕ} (f : ℕ → R) {Φ : FPS R n} (_hΦ0 : Φ 0 = 0)
    (α : Fin n → ℕ) :
    leftComp (ofUni f) Φ α = ∑ k ∈ Finset.range (mdeg α + 1), f k * fpsPow Φ k α := by
  unfold leftComp fpsComp
  refine Finset.sum_nbij (fun β : Fin 1 → ℕ => β 0) ?_ ?_ ?_ ?_
  · intro β hβ
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_degBox.mp hβ 0))
  · intro β₁ _ β₂ _ heq
    funext i; rw [Fin.eq_zero i]; exact heq
  · intro k hk
    refine ⟨fun _ => k, mem_degBox.mpr (fun _ => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), rfl⟩
  · intro β _
    have hmon : fpsMonomial (fun _ : Fin 1 => Φ) β = fpsPow Φ (β 0) := by
      unfold fpsMonomial
      have hfr : List.finRange 1 = [0] := rfl
      rw [hfr]; simp [fpsMul_one_left]
    rw [hmon]; rfl

private lemma fpsPow_congr_of_lt {n : ℕ} {Φ Ψ : FPS R n} (hΦ0 : Φ 0 = 0) (hΨ0 : Ψ 0 = 0)
    {d : ℕ} (hagree : ∀ β, mdeg β < d → Φ β = Ψ β) :
    ∀ (k : ℕ) (α : Fin n → ℕ), mdeg α < d + (k - 1) → fpsPow Φ k α = fpsPow Ψ k α
  | 0, _, _ => rfl
  | 1, α, h => by rw [fpsPow_one, fpsPow_one]; exact hagree α (by omega)
  | k + 2, α, h => by
    unfold fpsPow fpsMul
    refine Finset.sum_congr rfl (fun β hβ => ?_)
    have hsum := mdeg_sub_add (mem_leBox.mp hβ)
    by_cases hsub : α - β = 0
    · rw [hsub, hΦ0, hΨ0, mul_zero, mul_zero]
    · have hpos : 1 ≤ mdeg (α - β) := Nat.pos_of_ne_zero (fun h0 => hsub (mdeg_eq_zero_iff.mp h0))
      by_cases hβ0 : β = 0
      · have hlt : mdeg β < k + 1 := by rw [hβ0, mdeg_zero]; omega
        rw [fpsPow_eq_zero_of_lt hΦ0 (k + 1) hlt, fpsPow_eq_zero_of_lt hΨ0 (k + 1) hlt,
          zero_mul, zero_mul]
      · by_cases hβlt : mdeg β < k + 1
        · rw [fpsPow_eq_zero_of_lt hΦ0 (k + 1) hβlt, fpsPow_eq_zero_of_lt hΨ0 (k + 1) hβlt,
            zero_mul, zero_mul]
        · have hsub_lt : mdeg (α - β) < d := by omega
          have hβ_lt : mdeg β < d + ((k + 1) - 1) := by omega
          rw [fpsPow_congr_of_lt hΦ0 hΨ0 hagree (k + 1) β hβ_lt, hagree (α - β) hsub_lt]

private lemma leftComp_diff_at_deg {B : LTBase R} {n : ℕ} (f : FrobSeries B)
    {Φ Ψ : FPS R n} (hΦ0 : Φ 0 = 0) (hΨ0 : Ψ 0 = 0)
    {d : ℕ} (hd : 2 ≤ d) (hagree : ∀ β, mdeg β < d → Φ β = Ψ β)
    {α : Fin n → ℕ} (hα : mdeg α = d) :
    leftComp (ofUni f.coeff) Φ α - leftComp (ofUni f.coeff) Ψ α = B.π * (Φ α - Ψ α) := by
  rw [leftComp_eq_sum f.coeff hΦ0 α, leftComp_eq_sum f.coeff hΨ0 α, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 1]
  · rw [f.coeff_one, fpsPow_one, fpsPow_one, ← mul_sub]
  · intro k hk hk1
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [f.coeff_zero, zero_mul, zero_mul, sub_self]
    · have hk2 : 2 ≤ k := by omega
      have hlt : mdeg α < d + (k - 1) := by omega
      rw [fpsPow_congr_of_lt hΦ0 hΨ0 hagree k α hlt, sub_self]
  · intro h1; exact False.elim (h1 (Finset.mem_range.mpr (by omega)))

private lemma leftComp_frob_var_zero {B : LTBase R} {n : ℕ} (g : FrobSeries B) (i : Fin n) :
    leftComp (ofUni g.coeff) (fpsVar i) 0 = 0 := by
  unfold leftComp
  rw [fpsComp_zero_eval _ (fun _ => by simp [fpsVar, Ne.symm (unitIdx_ne_zero i)])]
  exact g.coeff_zero

private lemma leftComp_frob_var_unitIdx {B : LTBase R} {n : ℕ} (g : FrobSeries B) (i j : Fin n) :
    leftComp (ofUni g.coeff) (fpsVar i) (unitIdx j) = if j = i then B.π else 0 := by
  rw [leftComp_eq_sum g.coeff (by simp [fpsVar, Ne.symm (unitIdx_ne_zero i)]) (unitIdx j),
    mdeg_unitIdx, Finset.sum_range_succ, Finset.sum_range_one]
  rw [g.coeff_zero, zero_mul, zero_add, g.coeff_one, fpsPow_one]
  unfold fpsVar
  by_cases hji : j = i
  · subst hji; rw [if_pos rfl, mul_one, if_pos rfl]
  · have hne : unitIdx j ≠ unitIdx i := fun h => hji (by
      have := congrFun h j; simp [unitIdx, hji] at this)
    rw [if_neg hne, mul_zero, if_neg hji]

private lemma fpsMonomial_frob_var_at_eq_deg {B : LTBase R} {n : ℕ} (g : FrobSeries B)
    {β α : Fin n → ℕ} (hdeg : mdeg β = mdeg α) :
    fpsMonomial (fun i => leftComp (ofUni g.coeff) (fpsVar i)) β α =
      if α = β then B.π ^ mdeg α else 0 := by
  -- Every factor `g(X_i)` agrees with `π • X_i` on `mdeg ≤ 1`!
  -- General lemma: if `G i` agrees with `H i` on `mdeg ≤ 1` and `G i 0 = H i 0 = 0`,
  -- then `fpsMonomial G β α = fpsMonomial H β α` whenever `mdeg α = mdeg β`!
  have hagree : ∀ (G H : Fin n → FPS R n),
      (∀ i, G i 0 = 0) → (∀ i, H i 0 = 0) →
      (∀ i γ, mdeg γ = 1 → G i γ = H i γ) →
      ∀ (l : List (Fin n)) (α : Fin n → ℕ),
        mdeg α = (l.map β).sum →
        (l.foldl (fun acc i => fpsMul acc (fpsPow (G i) (β i))) fpsOne) α =
        (l.foldl (fun acc i => fpsMul acc (fpsPow (H i) (β i))) fpsOne) α := by
    intro G H hG0 hH0 h1
    have hpow_eq : ∀ (i : Fin n) (k : ℕ) (γ : Fin n → ℕ), mdeg γ = k →
        fpsPow (G i) k γ = fpsPow (H i) k γ := by
      intro i k
      induction k with
      | zero => intro γ _; rfl
      | succ k ih =>
        intro γ hγ
        unfold fpsPow fpsMul
        refine Finset.sum_congr rfl (fun δ hδ => ?_)
        have hsum := mdeg_sub_add (mem_leBox.mp hδ)
        by_cases h1lt : mdeg δ < k
        · rw [fpsPow_eq_zero_of_lt (hG0 i) k h1lt, fpsPow_eq_zero_of_lt (hH0 i) k h1lt,
            zero_mul, zero_mul]
        · by_cases hsub0 : γ - δ = 0
          · rw [hsub0, hG0 i, hH0 i, mul_zero, mul_zero]
          · have hsub_pos : 1 ≤ mdeg (γ - δ) :=
              Nat.pos_of_ne_zero (fun h0 => hsub0 (mdeg_eq_zero_iff.mp h0))
            have hδk : mdeg δ = k := by omega
            have hsub1 : mdeg (γ - δ) = 1 := by omega
            rw [ih δ hδk, h1 i (γ - δ) hsub1]
    intro l
    induction l with
    | nil => intro α _; rfl
    | cons x xs ih =>
      intro α hα
      simp only [List.map_cons, List.sum_cons, List.foldl_cons, fpsMul_one_left] at hα ⊢
      rw [foldl_fpsMul_shift (acc := fpsPow (G x) (β x)),
        foldl_fpsMul_shift (acc := fpsPow (H x) (β x))]
      show (∑ δ ∈ leBox α, fpsPow (G x) (β x) δ *
          (xs.foldl (fun acc j => fpsMul acc (fpsPow (G j) (β j))) fpsOne) (α - δ)) =
        (∑ δ ∈ leBox α, fpsPow (H x) (β x) δ *
          (xs.foldl (fun acc j => fpsMul acc (fpsPow (H j) (β j))) fpsOne) (α - δ))
      refine Finset.sum_congr rfl (fun δ hδ => ?_)
      have hsum := mdeg_sub_add (mem_leBox.mp hδ)
      by_cases h1lt : mdeg δ < β x
      · rw [fpsPow_eq_zero_of_lt (hG0 x) (β x) h1lt, fpsPow_eq_zero_of_lt (hH0 x) (β x) h1lt,
          zero_mul, zero_mul]
      · by_cases h2lt : mdeg (α - δ) < (xs.map β).sum
        · have hzero : ∀ (K : Fin n → FPS R n), (∀ i, K i 0 = 0) →
              (xs.foldl (fun acc j => fpsMul acc (fpsPow (K j) (β j))) fpsOne) (α - δ) = 0 := by
            intro K hK0
            clear ih hα h1lt hsum hδ
            induction xs generalizing δ α with
            | nil => simp at h2lt
            | cons y ys ihy =>
              simp only [List.map_cons, List.sum_cons, List.foldl_cons, fpsMul_one_left] at h2lt ⊢
              rw [foldl_fpsMul_shift]
              exact fpsMul_eq_zero_of_lt (fun γ hγ => fpsPow_eq_zero_of_lt (hK0 y) (β y) hγ)
                (fun γ hγ => ihy γ 0 (by
                  have hsub0 : γ - 0 = γ := funext (fun i => Nat.sub_zero _)
                  simpa [hsub0] using hγ)) h2lt
          rw [hzero G hG0, hzero H hH0, mul_zero, mul_zero]
        · have hδeq : mdeg δ = β x := by omega
          have hsubeq : mdeg (α - δ) = (xs.map β).sum := by omega
          rw [hpow_eq x (β x) δ hδeq, ih (α - δ) hsubeq]
  have hsum_list : ((List.finRange n).map β).sum = mdeg β := by
    unfold mdeg
    have hperm : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)).mpr ?_
      intro j; simp
    rw [← (hperm.map β).sum_eq]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have heq_mon : fpsMonomial (fun i => leftComp (ofUni g.coeff) (fpsVar i)) β α =
      fpsMonomial (fun i => B.π • (fpsVar i : FPS R n)) β α := by
    apply hagree _ _ (fun i => leftComp_frob_var_zero g i)
      (fun i => by simp [fpsVar, Ne.symm (unitIdx_ne_zero i)])
      (fun i γ hγ => by
        rcases mdeg_eq_one_iff.mp hγ with ⟨j, rfl⟩
        rw [leftComp_frob_var_unitIdx g i j]
        simp only [Pi.smul_apply, smul_eq_mul, fpsVar]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : unitIdx j ≠ unitIdx i := fun h => hji (by
            have := congrFun h j; simp [unitIdx, hji] at this)
          simp [hji, hne])
      (List.finRange n) α (by rw [hsum_list, hdeg])
  rw [heq_mon]
  -- Now evaluate `fpsMonomial (fun i => B.π • fpsVar i) β α = B.π ^ (mdeg β) * fpsMonomial fpsVar β α`
  have hpull : ∀ (l : List (Fin n)),
      l.foldl (fun acc i => fpsMul acc (fpsPow (B.π • (fpsVar i : FPS R n)) (β i))) fpsOne =
      (B.π ^ (l.map β).sum) •
        l.foldl (fun acc i => fpsMul acc (fpsPow (fpsVar i : FPS R n) (β i))) fpsOne := by
    intro l
    induction l with
    | nil => funext γ; simp [fpsOne]
    | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, fpsMul_one_left]
      rw [foldl_fpsMul_shift (acc := fpsPow (B.π • (fpsVar x : FPS R n)) (β x)),
        foldl_fpsMul_shift (acc := fpsPow (fpsVar x : FPS R n) (β x)),
        ih, fpsPow_smul, fpsMul_smul_left, fpsMul_smul_right]
      funext γ; simp only [Pi.smul_apply, smul_eq_mul, pow_add]; ring
  have hmon_pull : fpsMonomial (fun i => B.π • (fpsVar i : FPS R n)) β =
      (B.π ^ mdeg β) • fpsMonomial (fun i => (fpsVar i : FPS R n)) β := by
    unfold fpsMonomial; rw [hpull, hsum_list]
  rw [hmon_pull]
  simp only [Pi.smul_apply, smul_eq_mul, fpsMonomial_var_eval, hdeg]
  split_ifs <;> simp

private lemma rightComp_diff_at_deg {B : LTBase R} {n : ℕ} (g : FrobSeries B)
    {Φ Ψ : FPS R n} {d : ℕ} (hagree : ∀ β, mdeg β < d → Φ β = Ψ β)
    {α : Fin n → ℕ} (hα : mdeg α = d) :
    rightComp Φ (ofUni g.coeff) α - rightComp Ψ (ofUni g.coeff) α = B.π ^ d * (Φ α - Ψ α) := by
  unfold rightComp fpsComp
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single α]
  · rw [← sub_mul, fpsMonomial_frob_var_at_eq_deg g rfl, if_pos rfl, hα, mul_comm]
  · intro β _ hβα
    by_cases hlt : mdeg β < d
    · rw [hagree β hlt, sub_self]
    · by_cases hgt : d < mdeg β
      · rw [fpsMonomial_eq_zero_of_lt (fun i => leftComp_frob_var_zero g i) β (by omega),
          mul_zero, mul_zero, sub_self]
      · have heq : mdeg β = mdeg α := by omega
        rw [fpsMonomial_frob_var_at_eq_deg g heq, if_neg (Ne.symm hβα), mul_zero, mul_zero, sub_self]
  · intro hnot; exact False.elim (hnot (mem_degBox_of_mdeg_le le_rfl))

/-! ### 5. Congruence Modulo `π` and Frobenius on `FPS R n` -/

private def Congπ (B : LTBase R) (x y : R) : Prop := B.π ∣ (x - y)

private lemma congπ_refl (B : LTBase R) (x : R) : Congπ B x x := by
  simp [Congπ]

private lemma congπ_symm {B : LTBase R} {x y : R} (h : Congπ B x y) : Congπ B y x := by
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  have : y - x = -(x - y) := by ring
  rw [this, hk]; ring

private lemma congπ_trans {B : LTBase R} {x y z : R}
    (h1 : Congπ B x y) (h2 : Congπ B y z) : Congπ B x z := by
  rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
  refine ⟨k₁ + k₂, ?_⟩
  have : x - z = (x - y) + (y - z) := by ring
  rw [this, hk₁, hk₂]; ring

private lemma congπ_add {B : LTBase R} {x₁ y₁ x₂ y₂ : R}
    (h1 : Congπ B x₁ y₁) (h2 : Congπ B x₂ y₂) : Congπ B (x₁ + x₂) (y₁ + y₂) := by
  rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
  refine ⟨k₁ + k₂, ?_⟩
  have : (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by ring
  rw [this, hk₁, hk₂]; ring

private lemma congπ_mul {B : LTBase R} {x₁ y₁ x₂ y₂ : R}
    (h1 : Congπ B x₁ y₁) (h2 : Congπ B x₂ y₂) : Congπ B (x₁ * x₂) (y₁ * y₂) := by
  rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
  refine ⟨k₁ * x₂ + y₁ * k₂, ?_⟩
  have : x₁ * x₂ - y₁ * y₂ = (x₁ - y₁) * x₂ + y₁ * (x₂ - y₂) := by ring
  rw [this, hk₁, hk₂]; ring

private lemma congπ_sum {B : LTBase R} {ι : Type} (s : Finset ι) (f g : ι → R)
    (h : ∀ i ∈ s, Congπ B (f i) (g i)) : Congπ B (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [congπ_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congπ_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private def FpsCongπ (B : LTBase R) {n : ℕ} (F G : FPS R n) : Prop :=
  ∀ α, Congπ B (F α) (G α)

private lemma fpsCongπ_refl (B : LTBase R) {n : ℕ} (F : FPS R n) : FpsCongπ B F F :=
  fun _ => congπ_refl B _

private lemma fpsCongπ_trans {B : LTBase R} {n : ℕ} {F G H : FPS R n}
    (h1 : FpsCongπ B F G) (h2 : FpsCongπ B G H) : FpsCongπ B F H :=
  fun α => congπ_trans (h1 α) (h2 α)

private lemma fpsCongπ_add {B : LTBase R} {n : ℕ} {F₁ G₁ F₂ G₂ : FPS R n}
    (h1 : FpsCongπ B F₁ G₁) (h2 : FpsCongπ B F₂ G₂) : FpsCongπ B (F₁ + F₂) (G₁ + G₂) :=
  fun α => congπ_add (h1 α) (h2 α)

private lemma fpsCongπ_mul {B : LTBase R} {n : ℕ} {F₁ G₁ F₂ G₂ : FPS R n}
    (h1 : FpsCongπ B F₁ G₁) (h2 : FpsCongπ B F₂ G₂) :
    FpsCongπ B (fpsMul F₁ F₂) (fpsMul G₁ G₂) := fun α =>
  congπ_sum (leBox α) _ _ (fun β _ => congπ_mul (h1 β) (h2 (α - β)))

private lemma fpsCongπ_pow {B : LTBase R} {n : ℕ} {F G : FPS R n}
    (h : FpsCongπ B F G) (k : ℕ) : FpsCongπ B (fpsPow F k) (fpsPow G k) := by
  induction k with
  | zero => exact fpsCongπ_refl B _
  | succ k ih => exact fpsCongπ_mul ih h

private lemma fpsCongπ_monomial {B : LTBase R} {m n : ℕ} {G H : Fin m → FPS R n}
    (h : ∀ j, FpsCongπ B (G j) (H j)) (β : Fin m → ℕ) :
    FpsCongπ B (fpsMonomial G β) (fpsMonomial H β) := by
  unfold fpsMonomial
  suffices hgen : ∀ (l : List (Fin m)),
      FpsCongπ B (l.foldl (fun acc j => fpsMul acc (fpsPow (G j) (β j))) fpsOne)
                 (l.foldl (fun acc j => fpsMul acc (fpsPow (H j) (β j))) fpsOne) from
    hgen (List.finRange m)
  intro l
  induction l with
  | nil => exact fpsCongπ_refl B _
  | cons x xs ih =>
    simp only [List.foldl_cons, fpsMul_one_left]
    rw [foldl_fpsMul_shift (acc := fpsPow (G x) (β x)),
      foldl_fpsMul_shift (acc := fpsPow (H x) (β x))]
    exact fpsCongπ_mul (fpsCongπ_pow (h x) (β x)) ih

private lemma fpsPow_add_binomial {n : ℕ} (F G : FPS R n) :
    ∀ k : ℕ, fpsPow (F + G) k =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℕ) : R) • fpsMul (fpsPow F j) (fpsPow G (k - j))
  | 0 => by
    funext α; simp [fpsPow, fpsMul_one_left]
  | k + 1 => by
    rw [fpsPow, fpsPow_add_binomial F G k, fpsMul_add_right]
    have hmul_sum : ∀ (H : FPS R n),
        fpsMul (∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℕ) : R) • fpsMul (fpsPow F j) (fpsPow G (k - j))) H =
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℕ) : R) • fpsMul (fpsMul (fpsPow F j) (fpsPow G (k - j))) H := by
      intro H
      have hgen : ∀ (s : Finset ℕ) (A : ℕ → FPS R n),
          fpsMul (∑ j ∈ s, A j) H = ∑ j ∈ s, fpsMul (A j) H := by
        intro s A
        induction s using Finset.induction_on with
        | empty => simp [fpsMul_zero_left]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, fpsMul_add_left, ih, Finset.sum_insert ha]
      rw [hgen]
      refine Finset.sum_congr rfl (fun j _ => fpsMul_smul_left _ _ _)
    rw [hmul_sum F, hmul_sum G]
    have htermF : ∀ j ∈ Finset.range (k + 1),
        ((k.choose j : ℕ) : R) • fpsMul (fpsMul (fpsPow F j) (fpsPow G (k - j))) F =
        ((k.choose j : ℕ) : R) • fpsMul (fpsPow F (j + 1)) (fpsPow G (k - j)) := by
      intro j _
      rw [fpsMul_assoc, fpsMul_comm (fpsPow G (k - j)) F, ← fpsMul_assoc, ← fpsPow]
    have htermG : ∀ j ∈ Finset.range (k + 1),
        ((k.choose j : ℕ) : R) • fpsMul (fpsMul (fpsPow F j) (fpsPow G (k - j))) G =
        ((k.choose j : ℕ) : R) • fpsMul (fpsPow F j) (fpsPow G (k + 1 - j)) := by
      intro j hj
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [fpsMul_assoc, ← fpsPow, Nat.succ_sub hjle]
    rw [Finset.sum_congr rfl htermF, Finset.sum_congr rfl htermG]
    -- Reindex and combine via Pascal's identity `Nat.choose_succ_succ`
    funext α
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_range_succ' (f := fun j =>
      ((k + 1).choose j : R) * fpsMul (fpsPow F j) (fpsPow G (k + 1 - j)) α)]
    rw [Finset.sum_range_succ (f := fun j =>
      ((k + 1).choose (j + 1) : R) * fpsMul (fpsPow F (j + 1)) (fpsPow G (k + 1 - (j + 1))) α)]
    rw [Finset.sum_range_succ' (f := fun j =>
      (k.choose j : R) * fpsMul (fpsPow F j) (fpsPow G (k + 1 - j)) α)]
    rw [Finset.sum_range_succ (f := fun j =>
      (k.choose j : R) * fpsMul (fpsPow F (j + 1)) (fpsPow G (k - j)) α)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Nat.succ_sub_succ_eq_sub, Nat.cast_one, one_mul]
    have hmid :
        (∑ j ∈ Finset.range k,
          ((k + 1).choose (j + 1) : R) * fpsMul (fpsPow F (j + 1)) (fpsPow G (k - j)) α) =
        (∑ j ∈ Finset.range k,
          (k.choose j : R) * fpsMul (fpsPow F (j + 1)) (fpsPow G (k - j)) α) +
        (∑ j ∈ Finset.range k,
          (k.choose (j + 1) : R) * fpsMul (fpsPow F (j + 1)) (fpsPow G (k - j)) α) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hmid]; ring

private lemma fpsCongπ_pow_prime_add {B : LTBase R} {n : ℕ} (F G : FPS R n) :
    FpsCongπ B (fpsPow (F + G) B.p) (fpsPow F B.p + fpsPow G B.p) := by
  intro α
  rw [fpsPow_add_binomial F G B.p]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  have hp1 : 1 ≤ B.p := B.hp.one_lt.le
  have hp_eq : B.p = (B.p - 1) + 1 := (Nat.sub_add_cancel hp1).symm
  rw [Finset.sum_range_succ, hp_eq, Finset.sum_range_succ']
  rw [← hp_eq]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
    Nat.cast_one, one_mul, fpsPow_zero, fpsMul_one_left, fpsMul_one_right]
  have hzero : Congπ B (∑ j ∈ Finset.range (B.p - 1),
      ((B.p.choose (j + 1) : ℕ) : R) *
        fpsMul (fpsPow F (j + 1)) (fpsPow G (B.p - (j + 1))) α) 0 := by
    rw [← Finset.sum_const_zero]
    refine congπ_sum _ _ _ (fun j hj => ?_)
    have hj_lt : j + 1 < B.p := by
      have := Finset.mem_range.mp hj; omega
    have hdvd : B.p ∣ B.p.choose (j + 1) := B.hp.dvd_choose_self (Nat.succ_ne_zero j) hj_lt
    rcases hdvd with ⟨c, hc⟩
    rcases B.π_dvd_p with ⟨r, hr⟩
    refine ⟨r * (c : R) * fpsMul (fpsPow F (j + 1)) (fpsPow G (B.p - (j + 1))) α, ?_⟩
    rw [sub_zero, hc, Nat.cast_mul, hr]; ring
  have h1 : Congπ B
      ((∑ j ∈ Finset.range (B.p - 1),
          ((B.p.choose (j + 1) : ℕ) : R) *
            fpsMul (fpsPow F (j + 1)) (fpsPow G (B.p - (j + 1))) α) +
        fpsPow G B.p α + fpsPow F B.p α)
      (0 + fpsPow G B.p α + fpsPow F B.p α) :=
    congπ_add (congπ_add hzero (congπ_refl B _)) (congπ_refl B _)
  have heq : 0 + fpsPow G B.p α + fpsPow F B.p α = fpsPow F B.p α + fpsPow G B.p α := by ring
  have hrange : B.p - 1 + 1 = B.p := Nat.sub_add_cancel hp1
  have hsum_eq :
      (∑ x ∈ Finset.range B.p,
        (B.p.choose x : R) * fpsMul (fpsPow F x) (fpsPow G (B.p - x)) α) =
      (∑ j ∈ Finset.range (B.p - 1),
        (B.p.choose (j + 1) : R) * fpsMul (fpsPow F (j + 1)) (fpsPow G (B.p - (j + 1))) α) +
      fpsPow G B.p α := by
    conv_lhs => rw [← hrange, Finset.sum_range_succ']
    simp [fpsPow_zero, fpsMul_one_left, hrange]
  rw [← heq]
  have h2 :
      (∑ x ∈ Finset.range (B.p - 1),
        ((B.p.choose (x + 1) : ℕ) : R) *
          fpsMul (fpsPow F (x + 1)) (fpsPow G (B.p - (x + 1))) α) +
      fpsPow G B.p α + fpsPow F B.p α =
      (∑ x ∈ Finset.range B.p,
        ((B.p.choose x : ℕ) : R) *
          fpsMul (fpsPow F x) (fpsPow G (B.p - x)) α) + fpsPow F B.p α := by
    rw [hsum_eq]
  -- Wait: the goal after `sum_range_succ` + `sum_range_succ'` ALREADY has `B.p - 1`?
  -- No, `sum_range_succ` gave `range B.p`, then `sum_range_succ'` on `range B.p` only works if `B.p = k + 1`.
  -- So instead rewrite `range B.p` using `hrange` directly!
  exact h1

private lemma fpsCongπ_pow_prime_pow_add {B : LTBase R} {n : ℕ} (F G : FPS R n) :
    ∀ k : ℕ, FpsCongπ B (fpsPow (F + G) (B.p ^ k)) (fpsPow F (B.p ^ k) + fpsPow G (B.p ^ k))
  | 0 => by simp [fpsPow_one, fpsCongπ_refl]
  | k + 1 => by
    rw [pow_succ, fpsPow_mul, fpsPow_mul, fpsPow_mul]
    exact fpsCongπ_trans (fpsCongπ_pow (fpsCongπ_pow_prime_pow_add F G k) B.p)
      (fpsCongπ_pow_prime_add _ _)

private lemma fpsCongπ_pow_q_sum {B : LTBase R} {ι : Type} {n : ℕ} (s : Finset ι)
    (F : ι → FPS R n) :
    FpsCongπ B (fpsPow (∑ i ∈ s, F i) B.q) (∑ i ∈ s, fpsPow (F i) B.q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro α
    have hq_pos : 0 < B.q := pow_pos B.hp.pos B.N
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq_pos) with ⟨k, hk⟩
    rw [Finset.sum_empty, hk, fpsPow, fpsMul_zero_right]
    exact congπ_refl B _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact fpsCongπ_trans (fpsCongπ_pow_prime_pow_add (F a) (∑ i ∈ s, F i) B.N)
      (fpsCongπ_add (fpsCongπ_refl B _) ih)

private lemma fpsPow_q_monomial_var {B : LTBase R} {n : ℕ} (c : R) (β : Fin n → ℕ) :
    FpsCongπ B (fpsPow (c • fpsMonomial (fun i => (fpsVar i : FPS R n)) β) B.q)
               (c • fpsMonomial (fun i => (fpsVar i : FPS R n)) (B.q • β)) := by
  intro α
  rw [fpsPow_smul]
  have hmon_pow : ∀ k : ℕ,
      fpsPow (fpsMonomial (fun i : Fin n => (fpsVar i : FPS R n)) β) k =
      fpsMonomial (fun i : Fin n => (fpsVar i : FPS R n)) (k • β) := by
    intro k
    induction k with
    | zero => rw [fpsPow_zero, zero_smul, fpsMonomial_zero]
    | succ k ih =>
      rw [fpsPow, ih, ← fpsMonomial_add]
      congr 1; funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hmon_pow]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact congπ_mul (B.frob_fixed c) (congπ_refl B _)

private lemma frob_congruence_step {B : LTBase R} {n : ℕ} (f g : FrobSeries B)
    {P : FPS R n} (hP0 : P 0 = 0) (α : Fin n → ℕ) :
    B.π ∣ (leftComp (ofUni f.coeff) P α - rightComp P (ofUni g.coeff) α) := by
  -- 1. `leftComp f P α ≡ fpsPow P B.q α (mod π)`
  have hL : Congπ B (leftComp (ofUni f.coeff) P α) (fpsPow P B.q α) := by
    let M := max (mdeg α) B.q
    have hM1 : mdeg α ≤ M := le_max_left _ _
    have hM2 : B.q ≤ M := le_max_right _ _
    have hsum : leftComp (ofUni f.coeff) P α =
        ∑ k ∈ Finset.range (M + 1), f.coeff k * fpsPow P k α := by
      rw [leftComp_eq_sum f.coeff hP0 α]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM1)) (fun k _ hk => ?_)
      have hlt : mdeg α < k := by
        rw [Finset.mem_range] at hk; omega
      rw [fpsPow_eq_zero_of_lt hP0 k hlt, mul_zero]
    rw [hsum]
    have hrhs : fpsPow P B.q α =
        ∑ k ∈ Finset.range (M + 1), (if k = B.q then (1 : R) else 0) * fpsPow P k α := by
      rw [Finset.sum_eq_single B.q]
      · simp
      · intro k _ hk; simp [hk]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hM2)))
    rw [hrhs]
    exact congπ_sum _ _ _ (fun k _ => congπ_mul (f.coeff_mod_π k) (congπ_refl B _))
  -- 2. `fpsPow P B.q α ≡ ∑ β ∈ degBox n (mdeg α), P β * (if α = B.q • β then 1 else 0) (mod π)`
  have hM : Congπ B (fpsPow P B.q α)
      (∑ β ∈ degBox n (mdeg α), P β * fpsMonomial (fun i => (fpsVar i : FPS R n)) (B.q • β) α) := by
    let P_trunc : FPS R n :=
      ∑ β ∈ degBox n (mdeg α), P β • fpsMonomial (fun i => (fpsVar i : FPS R n)) β
    have hP_eq : ∀ γ : Fin n → ℕ, mdeg γ ≤ mdeg α → P γ = P_trunc γ := by
      intro γ hγ
      simp only [P_trunc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single γ]
      · rw [fpsMonomial_var_eval, if_pos rfl, mul_one]
      · intro β _ hβ; rw [fpsMonomial_var_eval, if_neg (Ne.symm hβ), mul_zero]
      · intro hnot; exact False.elim (hnot (mem_degBox_of_mdeg_le hγ))
    have hpow_eq : fpsPow P B.q α = fpsPow P_trunc B.q α := by
      suffices hgen : ∀ (k : ℕ) (γ : Fin n → ℕ), mdeg γ ≤ mdeg α →
          fpsPow P k γ = fpsPow P_trunc k γ from hgen B.q α le_rfl
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro γ hγ
        unfold fpsPow fpsMul
        refine Finset.sum_congr rfl (fun δ hδ => ?_)
        have hsum := mdeg_sub_add (mem_leBox.mp hδ)
        rw [ih δ (by omega), hP_eq (γ - δ) (by omega)]
    rw [hpow_eq]
    have h1 := fpsCongπ_pow_q_sum (B := B) (degBox n (mdeg α))
      (fun β => P β • fpsMonomial (fun i => (fpsVar i : FPS R n)) β) α
    have h2 : Congπ B
        ((∑ β ∈ degBox n (mdeg α),
          fpsPow (P β • fpsMonomial (fun i => (fpsVar i : FPS R n)) β) B.q) α)
        (∑ β ∈ degBox n (mdeg α),
          P β * fpsMonomial (fun i => (fpsVar i : FPS R n)) (B.q • β) α) := by
      simp only [Finset.sum_apply]
      exact congπ_sum _ _ _ (fun β _ => fpsPow_q_monomial_var (P β) β α)
    exact congπ_trans h1 h2
  -- 3. `rightComp P g α ≡ ∑ β ∈ degBox n (mdeg α), P β * fpsMonomial fpsVar (B.q • β) α (mod π)`
  have hR : Congπ B (rightComp P (ofUni g.coeff) α)
      (∑ β ∈ degBox n (mdeg α), P β * fpsMonomial (fun i => (fpsVar i : FPS R n)) (B.q • β) α) := by
    have hg_var : ∀ i : Fin n,
        FpsCongπ B (leftComp (ofUni g.coeff) (fpsVar i)) (fpsPow (fpsVar i) B.q) := by
      intro i γ
      let M := max (mdeg γ) B.q
      have hM1 : mdeg γ ≤ M := le_max_left _ _
      have hM2 : B.q ≤ M := le_max_right _ _
      have hvar0 : (fpsVar i : FPS R n) 0 = 0 := by simp [fpsVar, Ne.symm (unitIdx_ne_zero i)]
      have hsum : leftComp (ofUni g.coeff) (fpsVar i) γ =
          ∑ k ∈ Finset.range (M + 1), g.coeff k * fpsPow (fpsVar i) k γ := by
        rw [leftComp_eq_sum g.coeff hvar0 γ]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM1)) (fun k _ hk => ?_)
        have hlt : mdeg γ < k := by rw [Finset.mem_range] at hk; omega
        rw [fpsPow_eq_zero_of_lt hvar0 k hlt, mul_zero]
      rw [hsum]
      have hrhs : fpsPow (fpsVar i : FPS R n) B.q γ =
          ∑ k ∈ Finset.range (M + 1),
            (if k = B.q then (1 : R) else 0) * fpsPow (fpsVar i) k γ := by
        rw [Finset.sum_eq_single B.q]
        · simp
        · intro k _ hk; simp [hk]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hM2)))
      rw [hrhs]
      exact congπ_sum _ _ _ (fun k _ => congπ_mul (g.coeff_mod_π k) (congπ_refl B _))
    unfold rightComp fpsComp
    refine congπ_sum _ _ _ (fun β _ => congπ_mul (congπ_refl B _) ?_)
    have hmon_q : fpsMonomial (fun i => fpsPow (fpsVar i : FPS R n) B.q) β =
        fpsMonomial (fun i => (fpsVar i : FPS R n)) (B.q • β) := by
      unfold fpsMonomial
      congr 1; funext acc i
      rw [← fpsPow_mul]; rfl
    rw [← hmon_q]
    exact fpsCongπ_monomial hg_var β α
  exact congπ_trans hL (congπ_trans hM (congπ_symm hR))

/-! ### 6. Part (1): Lubin–Tate Fundamental Lemma -/

private lemma lubin_tate_unique {B : LTBase R} {n : ℕ} (f g : FrobSeries B) (a : Fin n → R)
    {Φ Ψ : FPS R n}
    (hΦ0 : Φ 0 = 0) (hΦ1 : ∀ i, Φ (unitIdx i) = a i)
    (hΦeq : leftComp (ofUni f.coeff) Φ = rightComp Φ (ofUni g.coeff))
    (hΨ0 : Ψ 0 = 0) (hΨ1 : ∀ i, Ψ (unitIdx i) = a i)
    (hΨeq : leftComp (ofUni f.coeff) Ψ = rightComp Ψ (ofUni g.coeff)) :
    Φ = Ψ := by
  suffices hdeg : ∀ (d : ℕ) (α : Fin n → ℕ), mdeg α = d → Φ α = Ψ α from
    funext (fun α => hdeg (mdeg α) α rfl)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro α hα
    rcases Nat.lt_or_ge d 2 with hlt | hd2
    · rcases Nat.eq_zero_or_pos d with rfl | hpos
      · have h0 := mdeg_eq_zero_iff.mp hα
        rw [h0, hΦ0, hΨ0]
      · have h1 : mdeg α = 1 := by omega
        rcases mdeg_eq_one_iff.mp h1 with ⟨i, rfl⟩
        rw [hΦ1 i, hΨ1 i]
    · have hagree : ∀ β, mdeg β < d → Φ β = Ψ β := fun β hβ => ih (mdeg β) hβ β rfl
      have hL := leftComp_diff_at_deg f hΦ0 hΨ0 hd2 hagree hα
      have hR := rightComp_diff_at_deg g hagree hα
      have hLR : leftComp (ofUni f.coeff) Φ α - leftComp (ofUni f.coeff) Ψ α =
          rightComp Φ (ofUni g.coeff) α - rightComp Ψ (ofUni g.coeff) α := by
        rw [hΦeq, hΨeq]
      rw [hL, hR] at hLR
      have hpow : B.π ^ d = B.π * B.π ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ, mul_comm]
      have hmul : B.π * ((B.π ^ (d - 1) - 1) * (Φ α - Ψ α)) = B.π * 0 := by
        rw [mul_zero]
        calc B.π * ((B.π ^ (d - 1) - 1) * (Φ α - Ψ α))
            = B.π * B.π ^ (d - 1) * (Φ α - Ψ α) - B.π * (Φ α - Ψ α) := by ring
          _ = B.π ^ d * (Φ α - Ψ α) - B.π * (Φ α - Ψ α) := by rw [hpow]
          _ = 0 := by rw [← hLR, sub_self]
      have hmul0 := B.π_nz _ _ hmul
      obtain ⟨u, hu⟩ := B.unit_pow_sub_one (d - 1) (by omega)
      have hsub0 : Φ α - Ψ α = 0 := by
        have h1 := congrArg (fun x => (u⁻¹ : Rˣ).val * x) hmul0
        rw [mul_zero, ← hu, ← mul_assoc] at h1
        have huinv : (u⁻¹ : Rˣ).val * u.val = 1 := Units.inv_mul u
        rw [huinv, one_mul] at h1
        exact h1
      exact sub_eq_zero.mp hsub0

private lemma lubin_tate_exists {B : LTBase R} {n : ℕ} (f g : FrobSeries B) (a : Fin n → R) :
    ∃ Φ : FPS R n,
      Φ 0 = 0 ∧ (∀ i, Φ (unitIdx i) = a i) ∧
      leftComp (ofUni f.coeff) Φ = rightComp Φ (ofUni g.coeff) := by
  -- Build degree-`d` truncations recursively
  have hstep : ∀ (d : ℕ), ∃ P : FPS R n,
      P 0 = 0 ∧
      (∀ i, 1 ≤ d → P (unitIdx i) = a i) ∧
      (∀ α, d < mdeg α → P α = 0) ∧
      (∀ α, mdeg α ≤ d → leftComp (ofUni f.coeff) P α = rightComp P (ofUni g.coeff) α) := by
    intro d
    induction d with
    | zero =>
      refine ⟨0, rfl, fun _ h => by omega, fun _ _ => rfl, fun α hα => ?_⟩
      have h0 := mdeg_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hα)
      subst h0
      unfold leftComp rightComp
      rw [fpsComp_zero_eval _ (fun _ => rfl), fpsComp_zero_eval _ (fun i => leftComp_frob_var_zero g i)]
      exact f.coeff_zero
    | succ d ih =>
      rcases d with _ | d
      · -- d + 1 = 1: linear polynomial `∑ a_i X_i`
        let P : FPS R n := fun α =>
          if h : mdeg α = 1 then
            ∑ i : Fin n, if α = unitIdx i then a i else 0
          else 0
        have hP0 : P 0 = 0 := by simp [P, mdeg_zero]
        have hP1 : ∀ i, P (unitIdx i) = a i := by
          intro i
          simp only [P, mdeg_unitIdx, dite_true]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            have hne : unitIdx i ≠ unitIdx j := fun h => hji (by
              have := congrFun h i; simp [unitIdx] at this; exact this.symm)
            simp [hne]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        refine ⟨P, hP0, fun i _ => hP1 i, fun α hα => ?_, fun α hα => ?_⟩
        · simp only [P, show mdeg α ≠ 1 by omega, dite_false]
        · rcases Nat.eq_zero_or_pos (mdeg α) with h0 | hpos
          · have hα0 := mdeg_eq_zero_iff.mp h0
            subst hα0
            unfold leftComp rightComp
            rw [fpsComp_zero_eval _ (fun _ => hP0),
              fpsComp_zero_eval _ (fun i => leftComp_frob_var_zero g i), hP0]
            exact f.coeff_zero
          · have h1 : mdeg α = 1 := by omega
            rcases mdeg_eq_one_iff.mp h1 with ⟨i, rfl⟩
            rw [leftComp_eq_sum f.coeff hP0 (unitIdx i), mdeg_unitIdx,
              Finset.sum_range_succ, Finset.sum_range_one, f.coeff_zero, zero_mul, zero_add,
              f.coeff_one, fpsPow_one, hP1 i]
            unfold rightComp
            rw [fpsComp_unitIdx_eval hP0 (fun j => leftComp_frob_var_zero g j) i]
            rw [Finset.sum_eq_single i]
            · rw [hP1 i, leftComp_frob_var_unitIdx g i i, if_pos rfl, mul_comm]
            · intro j _ hji
              rw [leftComp_frob_var_unitIdx g j i, if_neg (Ne.symm hji), mul_zero]
            · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · -- d + 2 ≥ 2: lift `P` of degree `d + 1` to `Q` of degree `d + 2`
        rcases ih with ⟨P, hP0, hP1, hPhigh, hPeq⟩
        obtain ⟨u, hu⟩ := B.unit_pow_sub_one (d + 1) (by omega)
        have hdiv : ∀ α : Fin n → ℕ,
            ∃ q : R, B.π * q = leftComp (ofUni f.coeff) P α - rightComp P (ofUni g.coeff) α := by
          intro α
          rcases frob_congruence_step f g hP0 α with ⟨q, hq⟩
          exact ⟨q, hq.symm⟩
        let Q : FPS R n := fun α =>
          if mdeg α = d + 2 then (u⁻¹ : Rˣ).val * (Classical.choose (hdiv α))
          else P α
        have hQ0 : Q 0 = 0 := by simp [Q, mdeg_zero, hP0]
        have hQagree : ∀ β, mdeg β < d + 2 → Q β = P β := fun β hβ => by
          simp only [Q, show mdeg β ≠ d + 2 by omega, ite_false]
        refine ⟨Q, hQ0, fun i _ => by rw [hQagree (unitIdx i) (by rw [mdeg_unitIdx]; omega)]; exact hP1 i (by omega),
          fun α hα => by simp only [Q, show mdeg α ≠ d + 2 by omega, ite_false]; exact hPhigh α (by omega),
          fun α hα => ?_⟩
        by_cases hlt : mdeg α < d + 2
        · -- For `mdeg α ≤ d + 1`, `leftComp f Q α = leftComp f P α` and `rightComp Q g α = rightComp P g α`
          have hL : leftComp (ofUni f.coeff) Q α = leftComp (ofUni f.coeff) P α := by
            rw [leftComp_eq_sum f.coeff hQ0 α, leftComp_eq_sum f.coeff hP0 α]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            congr 1
            rcases k with _ | k
            · rfl
            · exact fpsPow_congr_of_lt hQ0 hP0 hQagree (k + 1) α (by omega)
          have hR : rightComp Q (ofUni g.coeff) α = rightComp P (ofUni g.coeff) α :=
            fpsComp_congr_left (fun i => leftComp_frob_var_zero g i)
              (fun β hβ => hQagree β (by omega))
          rw [hL, hR]
          exact hPeq α (by omega)
        · have heq_d : mdeg α = d + 2 := by omega
          have hPα : P α = 0 := hPhigh α (by omega)
          have hL := leftComp_diff_at_deg f hQ0 hP0 (by omega : 2 ≤ d + 2) hQagree heq_d
          have hR := rightComp_diff_at_deg g hQagree heq_d
          have hQα : Q α = (u⁻¹ : Rˣ).val * Classical.choose (hdiv α) := by simp [Q, heq_d]
          have hspec := Classical.choose_spec (hdiv α)
          have hpow : B.π ^ (d + 2) = B.π * B.π ^ (d + 1) := by rw [pow_succ, mul_comm]
          have huinv : u.val * (u⁻¹ : Rˣ).val = 1 := Units.mul_inv u
          have hcalc : (B.π ^ (d + 2) - B.π) * (Q α - P α) =
              leftComp (ofUni f.coeff) P α - rightComp P (ofUni g.coeff) α := by
            rw [hPα, sub_zero, hQα, hpow]
            calc (B.π * B.π ^ (d + 1) - B.π) * ((u⁻¹ : Rˣ).val * Classical.choose (hdiv α))
                = B.π * ((B.π ^ (d + 1) - 1) * (u⁻¹ : Rˣ).val) * Classical.choose (hdiv α) := by ring
              _ = B.π * (u.val * (u⁻¹ : Rˣ).val) * Classical.choose (hdiv α) := by rw [← hu]
              _ = B.π * 1 * Classical.choose (hdiv α) := by rw [huinv]
              _ = B.π * Classical.choose (hdiv α) := by ring
              _ = leftComp (ofUni f.coeff) P α - rightComp P (ofUni g.coeff) α := hspec
          have hdiff : leftComp (ofUni f.coeff) Q α - rightComp Q (ofUni g.coeff) α = 0 := by
            calc leftComp (ofUni f.coeff) Q α - rightComp Q (ofUni g.coeff) α
                = (leftComp (ofUni f.coeff) Q α - leftComp (ofUni f.coeff) P α) -
                  (rightComp Q (ofUni g.coeff) α - rightComp P (ofUni g.coeff) α) +
                  (leftComp (ofUni f.coeff) P α - rightComp P (ofUni g.coeff) α) := by ring
              _ = B.π * (Q α - P α) - B.π ^ (d + 2) * (Q α - P α) +
                  (B.π ^ (d + 2) - B.π) * (Q α - P α) := by rw [hL, hR, ← hcalc]
              _ = 0 := by ring
          exact sub_eq_zero.mp hdiff
  -- Now assemble `Φ α := P_{mdeg α} α` (compatible across all degrees by uniqueness!)
  let P : ℕ → FPS R n := fun d => Classical.choose (hstep d)
  have hP0 : ∀ d, P d 0 = 0 := fun d => (Classical.choose_spec (hstep d)).1
  have hP1 : ∀ d i, 1 ≤ d → P d (unitIdx i) = a i :=
    fun d i hd => (Classical.choose_spec (hstep d)).2.1 i hd
  have hPeq : ∀ d α, mdeg α ≤ d →
      leftComp (ofUni f.coeff) (P d) α = rightComp (P d) (ofUni g.coeff) α :=
    fun d α hα => (Classical.choose_spec (hstep d)).2.2.2 α hα
  -- Compatibility: for `d₁ ≤ d₂` and `mdeg α ≤ d₁`, `P d₁ α = P d₂ α`!
  have hcompat : ∀ (d₁ d₂ : ℕ), d₁ ≤ d₂ → ∀ α, mdeg α ≤ d₁ → P d₁ α = P d₂ α := by
    intro d₁ d₂ hle
    suffices hdeg : ∀ (k : ℕ), k ≤ d₁ → ∀ α, mdeg α = k → P d₁ α = P d₂ α from
      fun α hα => hdeg (mdeg α) hα α rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk α hα
      rcases Nat.lt_or_ge k 2 with hlt | hk2
      · rcases Nat.eq_zero_or_pos k with rfl | hpos
        · rw [mdeg_eq_zero_iff.mp hα, hP0 d₁, hP0 d₂]
        · have h1 : mdeg α = 1 := by omega
          rcases mdeg_eq_one_iff.mp h1 with ⟨i, rfl⟩
          rw [hP1 d₁ i (by omega), hP1 d₂ i (by omega)]
      · have hagree : ∀ β, mdeg β < k → P d₁ β = P d₂ β :=
          fun β hβ => ih (mdeg β) hβ (by omega) β rfl
        have hL := leftComp_diff_at_deg f (hP0 d₁) (hP0 d₂) hk2 hagree hα
        have hR := rightComp_diff_at_deg g hagree hα
        have hLR : leftComp (ofUni f.coeff) (P d₁) α - leftComp (ofUni f.coeff) (P d₂) α =
            rightComp (P d₁) (ofUni g.coeff) α - rightComp (P d₂) (ofUni g.coeff) α := by
          rw [hPeq d₁ α (by omega), hPeq d₂ α (by omega)]
        rw [hL, hR] at hLR
        have hpow : B.π ^ k = B.π * B.π ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ, mul_comm]
        have hmul : B.π * ((B.π ^ (k - 1) - 1) * (P d₁ α - P d₂ α)) = B.π * 0 := by
          rw [mul_zero]
          calc B.π * ((B.π ^ (k - 1) - 1) * (P d₁ α - P d₂ α))
              = B.π * B.π ^ (k - 1) * (P d₁ α - P d₂ α) - B.π * (P d₁ α - P d₂ α) := by ring
            _ = B.π ^ k * (P d₁ α - P d₂ α) - B.π * (P d₁ α - P d₂ α) := by rw [hpow]
            _ = 0 := by rw [← hLR, sub_self]
        have hmul0 := B.π_nz _ _ hmul
        obtain ⟨u, hu⟩ := B.unit_pow_sub_one (k - 1) (by omega)
        have hsub0 : P d₁ α - P d₂ α = 0 := by
          have h1 := congrArg (fun x => (u⁻¹ : Rˣ).val * x) hmul0
          rw [mul_zero, ← hu, ← mul_assoc, Units.inv_mul, one_mul] at h1
          exact h1
        exact sub_eq_zero.mp hsub0
  let Φ : FPS R n := fun α => P (mdeg α) α
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hP0]
  have hΦ1 : ∀ i, Φ (unitIdx i) = a i := fun i => by simp [Φ, mdeg_unitIdx, hP1 1 i le_rfl]
  refine ⟨Φ, hΦ0, hΦ1, ?_⟩
  funext α
  have hagree : ∀ β, mdeg β ≤ mdeg α → Φ β = P (mdeg α) β :=
    fun β hβ => hcompat (mdeg β) (mdeg α) hβ β le_rfl
  have hL : leftComp (ofUni f.coeff) Φ α = leftComp (ofUni f.coeff) (P (mdeg α)) α := by
    rw [leftComp_eq_sum f.coeff hΦ0 α, leftComp_eq_sum f.coeff (hP0 (mdeg α)) α]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    suffices hgen : ∀ (k : ℕ) (γ : Fin n → ℕ), mdeg γ ≤ mdeg α →
        fpsPow Φ k γ = fpsPow (P (mdeg α)) k γ from hgen k α le_rfl
    intro j
    induction j with
    | zero => intro _ _; rfl
    | succ j ihj =>
      intro γ hγ
      unfold fpsPow fpsMul
      refine Finset.sum_congr rfl (fun δ hδ => ?_)
      have hsum := mdeg_sub_add (mem_leBox.mp hδ)
      rw [ihj δ (by omega), hagree (γ - δ) (by omega)]
  have hR : rightComp Φ (ofUni g.coeff) α = rightComp (P (mdeg α)) (ofUni g.coeff) α :=
    fpsComp_congr_left (fun i => leftComp_frob_var_zero g i) hagree
  rw [hL, hR]
  exact hPeq (mdeg α) α le_rfl

private lemma part1_fundamental {B : LTBase R} (n : ℕ) (f g : FrobSeries B) (a : Fin n → R) :
    ∃! Φ : FPS R n,
      Φ 0 = 0 ∧ (∀ i : Fin n, Φ (unitIdx i) = a i) ∧
      leftComp (ofUni f.coeff) Φ = rightComp Φ (ofUni g.coeff) := by
  obtain ⟨Φ, hΦ0, hΦ1, hΦeq⟩ := lubin_tate_exists f g a
  exact ⟨Φ, ⟨hΦ0, hΦ1, hΦeq⟩, fun Ψ ⟨hΨ0, hΨ1, hΨeq⟩ =>
    lubin_tate_unique f g a hΨ0 hΨ1 hΨeq hΦ0 hΦ1 hΦeq⟩

/-! ### 7. Helpers for Parts (2) and (3) via `fpsComp_assoc` and Uniqueness -/

private lemma rightComp_uni_eq {g Φ : FPS R 1} (_hΦ0 : Φ 0 = 0) (_hg0 : g 0 = 0) :
    rightComp Φ g = uniComp Φ g := by
  unfold rightComp uniComp
  congr 1; funext i
  rw [Fin.eq_zero i]
  exact fpsComp_var_right g

private lemma leftComp_uni_eq (f Φ : FPS R 1) :
    leftComp f Φ = uniComp f Φ := rfl

private lemma uniComp_zero_eval {f g : FPS R 1} (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    uniComp f g 0 = 0 := by
  rw [uniComp, fpsComp_zero_eval f (fun _ => hg0), hf0]

private lemma uniComp_unitIdx_eval {f g : FPS R 1} (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    uniComp f g (unitIdx 0) = f (unitIdx 0) * g (unitIdx 0) := by
  rw [uniComp, fpsComp_unitIdx_eval hf0 (fun _ => hg0) 0]
  simp

private lemma uniComp_assoc {f g h : FPS R 1} (hg0 : g 0 = 0) (hh0 : h 0 = 0) :
    uniComp (uniComp f g) h = uniComp f (uniComp g h) := by
  unfold uniComp
  rw [fpsComp_assoc f (fun _ => hg0) (fun _ => hh0)]

private lemma fpsComp_rightComp_comm {m n : ℕ} (F : FPS R m) {G : Fin m → FPS R n}
    {g : FPS R 1} (hG0 : ∀ j, G j 0 = 0) (hg0 : g 0 = 0) :
    rightComp (fpsComp F G) g = fpsComp F (fun j => rightComp (G j) g) := by
  unfold rightComp
  rw [fpsComp_assoc F hG0 (fun i => by
    rw [leftComp, fpsComp_zero_eval _ (fun _ => by simp [fpsVar, Ne.symm (unitIdx_ne_zero i)])]
    exact hg0)]

private lemma leftComp_fpsComp_assoc {m n : ℕ} (f : FPS R 1) (F : FPS R m)
    {G : Fin m → FPS R n} (hF0 : F 0 = 0) (hG0 : ∀ j, G j 0 = 0) :
    leftComp f (fpsComp F G) = fpsComp (leftComp f F) G := by
  unfold leftComp
  rw [fpsComp_assoc f (fun _ => hF0) hG0]

private lemma rightComp_frob_var {n : ℕ} (g : FPS R 1) (hg0 : g 0 = 0) (i : Fin n) :
    rightComp (fpsVar i) g = leftComp g (fpsVar i) := by
  unfold rightComp
  exact fpsComp_var_left i (fun j => by
    rw [leftComp, fpsComp_zero_eval _ (fun _ => by simp [fpsVar, Ne.symm (unitIdx_ne_zero j)])]
    exact hg0)

private lemma formalGroupLaw_linear {F : FPS R 2} (hF : IsFormalGroupLaw F) :
    F (unitIdx 0) = 1 ∧ F (unitIdx 1) = 1 := by
  rcases hF with ⟨hF0, hFX0, hF0Y, _, _⟩
  constructor
  · have h1 := congrFun hFX0 (unitIdx 0)
    rw [fpsComp_unitIdx_eval hF0 (fun j => by
      unfold pair2; split_ifs
      · simp [fpsVar, Ne.symm (unitIdx_ne_zero 0)]
      · rfl) 0] at h1
    rw [Fin.sum_univ_two] at h1
    simp [pair2, fpsVar] at h1
    exact h1
  · have h1 := congrFun hF0Y (unitIdx 0)
    rw [fpsComp_unitIdx_eval hF0 (fun j => by
      unfold pair2; split_ifs
      · rfl
      · simp [fpsVar, Ne.symm (unitIdx_ne_zero 0)]) 0] at h1
    rw [Fin.sum_univ_two] at h1
    simp [pair2, fpsVar] at h1
    exact h1

private lemma part2_formal_group {B : LTBase R} (f : FrobSeries B) :
    (∃! F : FPS R 2, IsFormalGroupLaw F ∧ IsFormalGroupHom F F (ofUni f.coeff)) ∧
    (∀ F : FPS R 2, IsFormalGroupLaw F → IsFormalGroupHom F F (ofUni f.coeff) →
      ∃! m : R → FPS R 1,
        (∀ a : R, m a 0 = 0 ∧ m a (unitIdx 0) = a ∧
          uniComp (ofUni f.coeff) (m a) = uniComp (m a) (ofUni f.coeff)) ∧
        m B.π = ofUni f.coeff ∧
        m 1 = fpsVar 0 ∧
        m 0 = 0 ∧
        (∀ a : R, IsFormalGroupHom F F (m a)) ∧
        (∀ a b : R, m (a + b) = fpsComp F (pair2 (m a) (m b))) ∧
        (∀ a b : R, m (a * b) = uniComp (m a) (m b))) := by
  have hf0 : ofUni f.coeff 0 = 0 := f.coeff_zero
  have hf1 : ofUni f.coeff (unitIdx 0) = B.π := f.coeff_one
  have hvar0 : ∀ (n : ℕ) (i : Fin n), (fpsVar i : FPS R n) 0 = 0 :=
    fun n i => by simp [fpsVar, Ne.symm (unitIdx_ne_zero i)]
  have hfg_ex : ∃! F : FPS R 2, IsFormalGroupLaw F ∧ IsFormalGroupHom F F (ofUni f.coeff) := by
    obtain ⟨F, hF0, hF1, hFeq⟩ := lubin_tate_exists f f (fun _ : Fin 2 => (1 : R))
    have hFX0 : fpsComp F (pair2 (fpsVar (n := 1) 0) 0) = fpsVar 0 := by
      have hG0 : ∀ j : Fin 2, pair2 (fpsVar (n := 1) 0) (0 : FPS R 1) j 0 = 0 := by
        intro j; unfold pair2; split_ifs; exact hvar0 1 0; rfl
      refine lubin_tate_unique f f (fun _ : Fin 1 => (1 : R))
        (by rw [fpsComp_zero_eval F hG0, hF0])
        (fun i => by
          rw [Fin.eq_zero i, fpsComp_unitIdx_eval hF0 hG0 0, Fin.sum_univ_two]
          simp [pair2, hF1, fpsVar])
        (by
          rw [leftComp_fpsComp_assoc _ F hF0 hG0, hFeq, fpsComp_rightComp_comm F hG0 hf0]
          unfold rightComp
          rw [fpsComp_assoc F (fun j => leftComp_frob_var_zero f j) hG0]
          congr 1; funext j
          by_cases hj : j = 0
          · subst hj
            rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 0) hG0, fpsComp_var_left 0 hG0]
            simp only [pair2, ite_true]
            exact (rightComp_frob_var _ hf0 0).symm
          · have hj1 : j = 1 := by fin_cases j <;> simp_all
            subst hj1
            rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 1) hG0, fpsComp_var_left 1 hG0]
            simp only [pair2, show (1 : Fin 2) ≠ 0 by decide, ite_false]
            funext α
            by_cases hα : α = 0
            · subst hα; unfold leftComp; rw [fpsComp_zero_eval _ (fun _ => rfl), hf0]
              simp [fpsComp_zero_left]
            · rw [leftComp_eq_sum f.coeff rfl α]
              have hsum0 : (∑ k ∈ Finset.range (mdeg α + 1), f.coeff k * fpsPow (0 : FPS R 1) k α) = 0 := by
                refine Finset.sum_eq_zero (fun k _ => ?_)
                rcases k with _ | k
                · rw [f.coeff_zero, zero_mul]
                · rw [fpsPow, fpsMul_zero_right]; simp
              rw [hsum0]; simp [fpsComp_zero_left])
        (hvar0 1 0)
        (fun i => by rw [Fin.eq_zero i]; simp [fpsVar])
        (by rw [rightComp_frob_var _ hf0 0])
    have hF0Y : fpsComp F (pair2 0 (fpsVar (n := 1) 0)) = fpsVar 0 := by
      have hG0 : ∀ j : Fin 2, pair2 (0 : FPS R 1) (fpsVar (n := 1) 0) j 0 = 0 := by
        intro j; unfold pair2; split_ifs; rfl; exact hvar0 1 0
      refine lubin_tate_unique f f (fun _ : Fin 1 => (1 : R))
        (by rw [fpsComp_zero_eval F hG0, hF0])
        (fun i => by
          rw [Fin.eq_zero i, fpsComp_unitIdx_eval hF0 hG0 0, Fin.sum_univ_two]
          simp [pair2, hF1, fpsVar])
        (by
          rw [leftComp_fpsComp_assoc _ F hF0 hG0, hFeq, fpsComp_rightComp_comm F hG0 hf0]
          unfold rightComp
          rw [fpsComp_assoc F (fun j => leftComp_frob_var_zero f j) hG0]
          congr 1; funext j
          by_cases hj : j = 0
          · subst hj
            rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 0) hG0, fpsComp_var_left 0 hG0]
            simp only [pair2, ite_true]
            funext α
            by_cases hα : α = 0
            · subst hα; unfold leftComp; rw [fpsComp_zero_eval _ (fun _ => rfl), hf0]
              simp [fpsComp_zero_left]
            · rw [leftComp_eq_sum f.coeff rfl α]
              have hsum0 : (∑ k ∈ Finset.range (mdeg α + 1), f.coeff k * fpsPow (0 : FPS R 1) k α) = 0 := by
                refine Finset.sum_eq_zero (fun k _ => ?_)
                rcases k with _ | k
                · rw [f.coeff_zero, zero_mul]
                · rw [fpsPow, fpsMul_zero_right]; simp
              rw [hsum0]; simp [fpsComp_zero_left]
          · have hj1 : j = 1 := by fin_cases j <;> simp_all
            subst hj1
            rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 1) hG0, fpsComp_var_left 1 hG0]
            simp only [pair2, show (1 : Fin 2) ≠ 0 by decide, ite_false]
            exact (rightComp_frob_var _ hf0 0).symm)
        (hvar0 1 0)
        (fun i => by rw [Fin.eq_zero i]; simp [fpsVar])
        (by rw [rightComp_frob_var _ hf0 0])
    have hFcomm : fpsComp F (pair2 (fpsVar (R := R) (n := 2) 1) (fpsVar 0)) = F := by
      have hG0 : ∀ j : Fin 2, pair2 (fpsVar (R := R) (n := 2) 1) (fpsVar 0) j 0 = 0 := by
        intro j; unfold pair2; split_ifs; exact hvar0 2 1; exact hvar0 2 0
      refine lubin_tate_unique f f (fun _ : Fin 2 => (1 : R))
        (by rw [fpsComp_zero_eval F hG0, hF0])
        (fun i => by
          rw [fpsComp_unitIdx_eval hF0 hG0 i, Fin.sum_univ_two]
          have h01 : (unitIdx (n := 2) 0) ≠ unitIdx 1 := fun h => by
            have := congrFun h 0; simp [unitIdx] at this
          have h10 : (unitIdx (n := 2) 1) ≠ unitIdx 0 := h01.symm
          fin_cases i <;> simp [pair2, hF1, fpsVar, h01, h10])
        (by
          rw [leftComp_fpsComp_assoc _ F hF0 hG0, hFeq, fpsComp_rightComp_comm F hG0 hf0]
          unfold rightComp
          rw [fpsComp_assoc F (fun j => leftComp_frob_var_zero f j) hG0]
          congr 1; funext j
          by_cases hj : j = 0
          · subst hj
            rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 0) hG0, fpsComp_var_left 0 hG0]
            simp only [pair2, ite_true]
            exact (rightComp_frob_var _ hf0 1).symm
          · have hj1 : j = 1 := by fin_cases j <;> simp_all
            subst hj1
            rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 1) hG0, fpsComp_var_left 1 hG0]
            simp only [pair2, show (1 : Fin 2) ≠ 0 by decide, ite_false]
            exact (rightComp_frob_var _ hf0 0).symm)
        hF0 hF1 hFeq
    have hFassoc :
        fpsComp F (pair2 (fpsComp F (pair2 (fpsVar (n := 3) 0) (fpsVar 1))) (fpsVar 2)) =
        fpsComp F (pair2 (fpsVar (n := 3) 0) (fpsComp F (pair2 (fpsVar 1) (fpsVar 2)))) := by
      have hG01 : ∀ j : Fin 2, pair2 (fpsVar (R := R) (n := 3) 0) (fpsVar 1) j 0 = 0 := by
        intro j; unfold pair2; split_ifs; exact hvar0 3 0; exact hvar0 3 1
      have hG12 : ∀ j : Fin 2, pair2 (fpsVar (R := R) (n := 3) 1) (fpsVar 2) j 0 = 0 := by
        intro j; unfold pair2; split_ifs; exact hvar0 3 1; exact hvar0 3 2
      have hGL0 : ∀ j : Fin 2,
          pair2 (fpsComp F (pair2 (fpsVar (R := R) (n := 3) 0) (fpsVar 1))) (fpsVar 2) j 0 = 0 := by
        intro j; by_cases hj : j = 0
        · subst hj; simp only [pair2, ite_true]; rw [fpsComp_zero_eval F hG01, hF0]
        · simp only [pair2, if_neg hj]; exact hvar0 3 2
      have hGR0 : ∀ j : Fin 2,
          pair2 (fpsVar (R := R) (n := 3) 0) (fpsComp F (pair2 (fpsVar 1) (fpsVar 2))) j 0 = 0 := by
        intro j; by_cases hj : j = 0
        · subst hj; simp only [pair2, ite_true]; exact hvar0 3 0
        · simp only [pair2, if_neg hj]; rw [fpsComp_zero_eval F hG12, hF0]
      have hne3 : ∀ a b : Fin 3, a ≠ b → (unitIdx (n := 3) a) ≠ unitIdx b := fun a b hab h => by
        have := congrFun h a; simp [unitIdx, hab] at this
      refine lubin_tate_unique f f (fun _ : Fin 3 => (1 : R))
        (by rw [fpsComp_zero_eval F hGL0, hF0])
        (fun i => by
          rw [fpsComp_unitIdx_eval hF0 hGL0 i, Fin.sum_univ_two]
          simp only [pair2, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, hF1, one_mul,
            fpsComp_unitIdx_eval hF0 hG01 i]
          fin_cases i <;> simp [fpsVar, hne3 0 1 (by decide), hne3 0 2 (by decide),
            hne3 1 0 (by decide), hne3 1 2 (by decide), hne3 2 0 (by decide), hne3 2 1 (by decide)])
        (by
          rw [leftComp_fpsComp_assoc _ F hF0 hGL0, hFeq, fpsComp_rightComp_comm F hGL0 hf0]
          unfold rightComp
          rw [fpsComp_assoc F (fun j => leftComp_frob_var_zero f j) hGL0]
          congr 1; funext j
          by_cases hj : j = 0
          · subst hj
            rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 0) hGL0, fpsComp_var_left 0 hGL0]
            simp only [pair2, ite_true]
            rw [leftComp_fpsComp_assoc _ F hF0 hG01, hFeq]
            change fpsComp (rightComp F (ofUni f.coeff)) _ = rightComp (fpsComp F _) (ofUni f.coeff)
            rw [fpsComp_rightComp_comm F hG01 hf0]
            unfold rightComp
            rw [fpsComp_assoc F (fun k => leftComp_frob_var_zero f k) hG01]
            congr 1; funext k
            by_cases hk : k = 0
            · subst hk
              rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 0) hG01, fpsComp_var_left 0 hG01]
              simp only [pair2, ite_true]
              exact (rightComp_frob_var _ hf0 0).symm
            · have hk1 : k = 1 := by fin_cases k <;> simp_all
              subst hk1
              rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 1) hG01, fpsComp_var_left 1 hG01]
              simp only [pair2, show (1 : Fin 2) ≠ 0 by decide, ite_false]
              exact (rightComp_frob_var _ hf0 1).symm
          · have hj1 : j = 1 := by fin_cases j <;> simp_all
            subst hj1
            rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 1) hGL0, fpsComp_var_left 1 hGL0]
            simp only [pair2, show (1 : Fin 2) ≠ 0 by decide, ite_false]
            exact (rightComp_frob_var _ hf0 2).symm)
        (by rw [fpsComp_zero_eval F hGR0, hF0])
        (fun i => by
          rw [fpsComp_unitIdx_eval hF0 hGR0 i, Fin.sum_univ_two]
          simp only [pair2, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, hF1, one_mul,
            fpsComp_unitIdx_eval hF0 hG12 i]
          fin_cases i <;> simp [fpsVar, hne3 0 1 (by decide), hne3 0 2 (by decide),
            hne3 1 0 (by decide), hne3 1 2 (by decide), hne3 2 0 (by decide), hne3 2 1 (by decide)])
        (by
          rw [leftComp_fpsComp_assoc _ F hF0 hGR0, hFeq, fpsComp_rightComp_comm F hGR0 hf0]
          unfold rightComp
          rw [fpsComp_assoc F (fun j => leftComp_frob_var_zero f j) hGR0]
          congr 1; funext j
          by_cases hj : j = 0
          · subst hj
            rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 0) hGR0, fpsComp_var_left 0 hGR0]
            simp only [pair2, ite_true]
            exact (rightComp_frob_var _ hf0 0).symm
          · have hj1 : j = 1 := by fin_cases j <;> simp_all
            subst hj1
            rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 1) hGR0, fpsComp_var_left 1 hGR0]
            simp only [pair2, show (1 : Fin 2) ≠ 0 by decide, ite_false]
            rw [leftComp_fpsComp_assoc _ F hF0 hG12, hFeq]
            change fpsComp (rightComp F (ofUni f.coeff)) _ = rightComp (fpsComp F _) (ofUni f.coeff)
            rw [fpsComp_rightComp_comm F hG12 hf0]
            unfold rightComp
            rw [fpsComp_assoc F (fun k => leftComp_frob_var_zero f k) hG12]
            congr 1; funext k
            by_cases hk : k = 0
            · subst hk
              rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 0) hG12, fpsComp_var_left 0 hG12]
              simp only [pair2, ite_true]
              exact (rightComp_frob_var _ hf0 1).symm
            · have hk1 : k = 1 := by fin_cases k <;> simp_all
              subst hk1
              rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 1) hG12, fpsComp_var_left 1 hG12]
              simp only [pair2, show (1 : Fin 2) ≠ 0 by decide, ite_false]
              exact (rightComp_frob_var _ hf0 2).symm)
    refine ⟨F, ⟨⟨hF0, hFX0, hF0Y, hFcomm, hFassoc⟩, ⟨hf0, hFeq⟩⟩, ?_⟩
    rintro F' ⟨hF'law, ⟨_, hF'eq⟩⟩
    have hF'lin := formalGroupLaw_linear hF'law
    exact lubin_tate_unique f f (fun _ => 1) hF'law.1
      (fun i => by fin_cases i; exact hF'lin.1; exact hF'lin.2) hF'eq hF0 hF1 hFeq
  refine ⟨hfg_ex, ?_⟩
  intro F hFlaw hFhom
  have hF0 : F 0 = 0 := hFlaw.1
  have hFlin := formalGroupLaw_linear hFlaw
  have hF1 : ∀ i : Fin 2, F (unitIdx i) = 1 := fun i => by fin_cases i; exact hFlin.1; exact hFlin.2
  have hFeq : leftComp (ofUni f.coeff) F = rightComp F (ofUni f.coeff) := hFhom.2
  -- Define `m : R → FPS R 1` via `lubin_tate_exists f f (fun _ => a)`
  let m : R → FPS R 1 := fun a => Classical.choose (lubin_tate_exists f f (fun _ : Fin 1 => a))
  have hm0 : ∀ a, m a 0 = 0 := fun a => (Classical.choose_spec (lubin_tate_exists f f (fun _ : Fin 1 => a))).1
  have hm1 : ∀ a, m a (unitIdx 0) = a :=
    fun a => (Classical.choose_spec (lubin_tate_exists f f (fun _ : Fin 1 => a))).2.1 0
  have hmeq : ∀ a, uniComp (ofUni f.coeff) (m a) = uniComp (m a) (ofUni f.coeff) := fun a => by
    have h := (Classical.choose_spec (lubin_tate_exists f f (fun _ : Fin 1 => a))).2.2
    rw [leftComp_uni_eq, rightComp_uni_eq (hm0 a) hf0] at h
    exact h
  have hm_uniq : ∀ (a : R) (φ : FPS R 1),
      φ 0 = 0 → φ (unitIdx 0) = a → uniComp (ofUni f.coeff) φ = uniComp φ (ofUni f.coeff) →
      φ = m a := fun a φ h0 h1 heq => by
    refine lubin_tate_unique f f (fun _ => a) h0 (fun i => by rw [Fin.eq_zero i]; exact h1)
      (by rw [leftComp_uni_eq, rightComp_uni_eq h0 hf0]; exact heq)
      (hm0 a) (fun i => by rw [Fin.eq_zero i]; exact hm1 a)
      (by rw [leftComp_uni_eq, rightComp_uni_eq (hm0 a) hf0]; exact hmeq a)
  refine ⟨m, ⟨fun a => ⟨hm0 a, hm1 a, hmeq a⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hm_uniq B.π (ofUni f.coeff) hf0 hf1 rfl).symm
  · exact (hm_uniq 1 (fpsVar 0) (hvar0 1 0) (by simp [fpsVar])
      (by
        have hfun : (fun _ : Fin 1 => (fpsVar (0 : Fin 1) : FPS R 1)) = fun i => fpsVar i :=
          funext (fun i => by rw [Fin.eq_zero i])
        rw [uniComp, hfun, fpsComp_var_right, uniComp, fpsComp_var_left 0 (fun _ => hf0)])).symm
  · exact (hm_uniq 0 0 rfl rfl (by
      have hR : uniComp (0 : FPS R 1) (ofUni f.coeff) = 0 := by
        unfold uniComp; exact fpsComp_zero_left _
      rw [hR]
      funext α
      by_cases hα : α = 0
      · subst hα; rw [uniComp, fpsComp_zero_eval _ (fun _ => rfl), hf0]; rfl
      · rw [← leftComp_uni_eq, leftComp_eq_sum f.coeff rfl α]
        refine Finset.sum_eq_zero (fun k _ => ?_)
        rcases k with _ | k
        · rw [f.coeff_zero, zero_mul]
        · rw [fpsPow, fpsMul_zero_right]; simp)).symm
  · intro a
    refine ⟨hm0 a, ?_⟩
    have hL0 : leftComp (m a) F 0 = 0 := by rw [leftComp, fpsComp_zero_eval _ (fun _ => hF0), hm0 a]
    have hR0 : rightComp F (m a) 0 = 0 := by
      rw [rightComp, fpsComp_zero_eval _ (fun i => by rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 i), hm0 a]), hF0]
    refine lubin_tate_unique f f (fun _ : Fin 2 => a) hL0
      (fun i => by rw [leftComp, fpsComp_unitIdx_eval (hm0 a) (fun _ => hF0) i]; simp [hm1 a, hF1 i])
      (by
        have h1 : leftComp (ofUni f.coeff) (leftComp (m a) F) =
            leftComp (uniComp (ofUni f.coeff) (m a)) F := by
          unfold leftComp uniComp
          rw [fpsComp_assoc (ofUni f.coeff) (fun _ => hm0 a) (fun _ => hF0)]
        have h2 : leftComp (uniComp (m a) (ofUni f.coeff)) F =
            leftComp (m a) (leftComp (ofUni f.coeff) F) := by
          unfold leftComp uniComp
          rw [fpsComp_assoc (m a) (fun _ => hf0) (fun _ => hF0)]
        have hRf : rightComp F (ofUni f.coeff) =
            fpsComp F (fun j => leftComp (ofUni f.coeff) (fpsVar j)) := rfl
        rw [h1, hmeq a, h2, hFeq, hRf, leftComp_fpsComp_assoc (m a) F hF0
          (fun j => leftComp_frob_var_zero f j)]
        rfl)
      hR0
      (fun i => by
        rw [rightComp, fpsComp_unitIdx_eval hF0
          (fun j => by rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 j), hm0 a]) i,
          Fin.sum_univ_two]
        have hlv : ∀ j k : Fin 2,
            leftComp (m a) (fpsVar j) (unitIdx k) = if k = j then a else 0 := fun j k => by
          rw [leftComp, fpsComp_unitIdx_eval (hm0 a) (fun _ => hvar0 2 j) k]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hm1 a, fpsVar]
          by_cases hkj : k = j
          · subst hkj; simp
          · have hne : unitIdx k ≠ unitIdx j := fun h => hkj (by
              have := congrFun h k; simp [unitIdx, hkj] at this)
            simp [hkj, hne]
        fin_cases i <;> simp [hF1, hlv])
      (by
        have hR : rightComp F (m a) = fpsComp F (fun j => leftComp (m a) (fpsVar j)) := rfl
        rw [hR, leftComp_fpsComp_assoc _ F hF0
          (fun j => by rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 j), hm0 a]),
          hFeq, fpsComp_rightComp_comm F
          (fun j => by rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 j), hm0 a]) hf0]
        unfold rightComp
        rw [fpsComp_assoc F (fun j => leftComp_frob_var_zero f j)
          (fun j => by rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 j), hm0 a])]
        congr 1; funext j
        have h1 : leftComp (ofUni f.coeff) (leftComp (m a) (fpsVar j)) =
            leftComp (uniComp (ofUni f.coeff) (m a)) (fpsVar j) := by
          unfold leftComp uniComp
          rw [fpsComp_assoc (ofUni f.coeff) (fun _ => hm0 a) (fun _ => hvar0 2 j)]
        have h2 : leftComp (uniComp (m a) (ofUni f.coeff)) (fpsVar j) =
            leftComp (m a) (leftComp (ofUni f.coeff) (fpsVar j)) := by
          unfold leftComp uniComp
          rw [fpsComp_assoc (m a) (fun _ => hf0) (fun _ => hvar0 2 j)]
        have hlv0 : ∀ k : Fin 2, leftComp (m a) (fpsVar k) 0 = 0 := fun k => by
          rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 k), hm0 a]
        rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 j) hlv0,
          fpsComp_var_left j hlv0, h1, hmeq a, h2]
        rw [show leftComp (m a) (fpsVar j) = fpsComp (m a) (fun _ => fpsVar j) from rfl,
          fpsComp_assoc (m a) (fun _ => hvar0 2 j) (fun i => leftComp_frob_var_zero f i)]
        change fpsComp (m a) _ = fpsComp (m a) _
        congr 1; funext _; exact (rightComp_frob_var _ hf0 j).symm)
  · intro a b
    have hG0 : ∀ j : Fin 2, pair2 (m a) (m b) j 0 = 0 := by
      intro j; unfold pair2; split_ifs; exact hm0 a; exact hm0 b
    refine (hm_uniq (a + b) (fpsComp F (pair2 (m a) (m b)))
      (by rw [fpsComp_zero_eval F hG0, hF0])
      (by rw [fpsComp_unitIdx_eval hF0 hG0 0, Fin.sum_univ_two]; simp [pair2, hF1, hm1])
      (by
        rw [← leftComp_uni_eq, leftComp_fpsComp_assoc _ F hF0 hG0, hFeq,
          ← rightComp_uni_eq (by rw [fpsComp_zero_eval F hG0, hF0]) hf0,
          fpsComp_rightComp_comm F hG0 hf0]
        unfold rightComp
        rw [fpsComp_assoc F (fun j => leftComp_frob_var_zero f j) hG0]
        congr 1; funext j
        by_cases hj : j = 0
        · subst hj
          rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 0) hG0, fpsComp_var_left 0 hG0]
          simp only [pair2, ite_true]
          rw [leftComp_uni_eq, hmeq a, ← rightComp_uni_eq (hm0 a) hf0]
          rfl
        · have hj1 : j = 1 := by fin_cases j <;> simp_all
          subst hj1
          rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 1) hG0, fpsComp_var_left 1 hG0]
          simp only [pair2, show (1 : Fin 2) ≠ 0 by decide, ite_false]
          rw [leftComp_uni_eq, hmeq b, ← rightComp_uni_eq (hm0 b) hf0]
          rfl)).symm
  · intro a b
    refine (hm_uniq (a * b) (uniComp (m a) (m b))
      (uniComp_zero_eval (hm0 a) (hm0 b))
      (by rw [uniComp_unitIdx_eval (hm0 a) (hm0 b), hm1 a, hm1 b])
      (by rw [← uniComp_assoc (hm0 a) (hm0 b), hmeq a, uniComp_assoc hf0 (hm0 b),
        hmeq b, ← uniComp_assoc (hm0 b) hf0])).symm
  · rintro m' ⟨hm'prop, _⟩
    funext a
    exact hm_uniq a (m' a) (hm'prop a).1 (hm'prop a).2.1 (hm'prop a).2.2

private lemma part3_canonical_iso {B : LTBase R}
    (f g : FrobSeries B) (F_f F_g : FPS R 2) (m_f m_g : R → FPS R 1)
    (hFf_law : IsFormalGroupLaw F_f) (hFf_hom : IsFormalGroupHom F_f F_f (ofUni f.coeff))
    (hmf : ∀ a : R, m_f a 0 = 0 ∧ m_f a (unitIdx 0) = a ∧
      uniComp (ofUni f.coeff) (m_f a) = uniComp (m_f a) (ofUni f.coeff))
    (hFg_law : IsFormalGroupLaw F_g) (hFg_hom : IsFormalGroupHom F_g F_g (ofUni g.coeff))
    (hmg : ∀ a : R, m_g a 0 = 0 ∧ m_g a (unitIdx 0) = a ∧
      uniComp (ofUni g.coeff) (m_g a) = uniComp (m_g a) (ofUni g.coeff)) :
    ∃! θ : FPS R 1,
      θ (unitIdx 0) = 1 ∧
      IsFormalGroupHom F_f F_g θ ∧
      uniComp (ofUni g.coeff) θ = uniComp θ (ofUni f.coeff) ∧
      (∀ a : R, uniComp θ (m_f a) = uniComp (m_g a) θ) := by
  have hf0 : ofUni f.coeff 0 = 0 := f.coeff_zero
  have hg0 : ofUni g.coeff 0 = 0 := g.coeff_zero
  have hvar0 : ∀ (n : ℕ) (i : Fin n), (fpsVar i : FPS R n) 0 = 0 :=
    fun n i => by simp [fpsVar, Ne.symm (unitIdx_ne_zero i)]
  obtain ⟨θ, hθ0, hθ1, hθeq_raw⟩ := lubin_tate_exists g f (fun _ : Fin 1 => (1 : R))
  have hθeq : uniComp (ofUni g.coeff) θ = uniComp θ (ofUni f.coeff) := by
    rw [leftComp_uni_eq, rightComp_uni_eq hθ0 hf0] at hθeq_raw; exact hθeq_raw
  have hFf_lin := formalGroupLaw_linear hFf_law
  have hFg_lin := formalGroupLaw_linear hFg_law
  have hFf1 : ∀ i : Fin 2, F_f (unitIdx i) = 1 := fun i => by fin_cases i; exact hFf_lin.1; exact hFf_lin.2
  have hFg1 : ∀ i : Fin 2, F_g (unitIdx i) = 1 := fun i => by fin_cases i; exact hFg_lin.1; exact hFg_lin.2
  have hθ_hom : IsFormalGroupHom F_f F_g θ := by
    refine ⟨hθ0, ?_⟩
    have hL0 : leftComp θ F_f 0 = 0 := by rw [leftComp, fpsComp_zero_eval _ (fun _ => hFf_law.1), hθ0]
    have hR0 : rightComp F_g θ 0 = 0 := by
      rw [rightComp, fpsComp_zero_eval _
        (fun i => by rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 i), hθ0]), hFg_law.1]
    refine lubin_tate_unique g f (fun _ : Fin 2 => (1 : R)) hL0
      (fun i => by rw [leftComp, fpsComp_unitIdx_eval hθ0 (fun _ => hFf_law.1) i]; simp [hθ1 0, hFf1 i])
      (by
        have h1 : leftComp (ofUni g.coeff) (leftComp θ F_f) =
            leftComp (uniComp (ofUni g.coeff) θ) F_f := by
          unfold leftComp uniComp; rw [fpsComp_assoc (ofUni g.coeff) (fun _ => hθ0) (fun _ => hFf_law.1)]
        have h2 : leftComp (uniComp θ (ofUni f.coeff)) F_f =
            leftComp θ (leftComp (ofUni f.coeff) F_f) := by
          unfold leftComp uniComp; rw [fpsComp_assoc θ (fun _ => hf0) (fun _ => hFf_law.1)]
        have hRf : rightComp F_f (ofUni f.coeff) =
            fpsComp F_f (fun j => leftComp (ofUni f.coeff) (fpsVar j)) := rfl
        rw [h1, hθeq, h2, hFf_hom.2, hRf, leftComp_fpsComp_assoc θ F_f hFf_law.1
          (fun j => leftComp_frob_var_zero f j)]
        rfl)
      hR0
      (fun i => by
        rw [rightComp, fpsComp_unitIdx_eval hFg_law.1
          (fun j => by rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 j), hθ0]) i,
          Fin.sum_univ_two]
        have hlv : ∀ j k : Fin 2,
            leftComp θ (fpsVar j) (unitIdx k) = if k = j then 1 else 0 := fun j k => by
          rw [leftComp, fpsComp_unitIdx_eval hθ0 (fun _ => hvar0 2 j) k]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hθ1 0, fpsVar]
          by_cases hkj : k = j
          · subst hkj; simp
          · have hne : unitIdx k ≠ unitIdx j := fun h => hkj (by
              have := congrFun h k; simp [unitIdx, hkj] at this)
            simp [hkj, hne]
        fin_cases i <;> simp [hFg1, hlv])
      (by
        have hRg : rightComp F_g θ = fpsComp F_g (fun j => leftComp θ (fpsVar j)) := rfl
        rw [hRg, leftComp_fpsComp_assoc _ F_g hFg_law.1
          (fun j => by rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 j), hθ0]),
          hFg_hom.2, fpsComp_rightComp_comm F_g
          (fun j => by rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 j), hθ0]) hf0]
        unfold rightComp
        rw [fpsComp_assoc F_g (fun j => leftComp_frob_var_zero g j)
          (fun j => by rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 j), hθ0])]
        congr 1; funext j
        have h1 : leftComp (ofUni g.coeff) (leftComp θ (fpsVar j)) =
            leftComp (uniComp (ofUni g.coeff) θ) (fpsVar j) := by
          unfold leftComp uniComp; rw [fpsComp_assoc (ofUni g.coeff) (fun _ => hθ0) (fun _ => hvar0 2 j)]
        have h2 : leftComp (uniComp θ (ofUni f.coeff)) (fpsVar j) =
            leftComp θ (leftComp (ofUni f.coeff) (fpsVar j)) := by
          unfold leftComp uniComp; rw [fpsComp_assoc θ (fun _ => hf0) (fun _ => hvar0 2 j)]
        have hθv0 : ∀ k : Fin 2, leftComp θ (fpsVar k) 0 = 0 := fun k => by
          rw [leftComp, fpsComp_zero_eval _ (fun _ => hvar0 2 k), hθ0]
        rw [← leftComp_fpsComp_assoc _ _ (hvar0 2 j) hθv0, fpsComp_var_left j hθv0, h1, hθeq, h2]
        rw [show leftComp θ (fpsVar j) = fpsComp θ (fun _ => fpsVar j) from rfl,
          fpsComp_assoc θ (fun _ => hvar0 2 j) (fun i => leftComp_frob_var_zero f i)]
        change fpsComp θ _ = fpsComp θ _
        congr 1; funext _; exact (rightComp_frob_var _ hf0 j).symm)
  have hθ_mod : ∀ a : R, uniComp θ (m_f a) = uniComp (m_g a) θ := fun a => by
    refine lubin_tate_unique g f (fun _ : Fin 1 => a)
      (uniComp_zero_eval hθ0 (hmf a).1)
      (fun i => by rw [Fin.eq_zero i, uniComp_unitIdx_eval hθ0 (hmf a).1, hθ1 0, (hmf a).2.1, one_mul])
      (by
        rw [leftComp_uni_eq, rightComp_uni_eq (uniComp_zero_eval hθ0 (hmf a).1) hf0,
          ← uniComp_assoc hθ0 (hmf a).1, hθeq, uniComp_assoc hf0 (hmf a).1,
          (hmf a).2.2, ← uniComp_assoc (hmf a).1 hf0])
      (uniComp_zero_eval (hmg a).1 hθ0)
      (fun i => by rw [Fin.eq_zero i, uniComp_unitIdx_eval (hmg a).1 hθ0, (hmg a).2.1, hθ1 0, mul_one])
      (by
        rw [leftComp_uni_eq, rightComp_uni_eq (uniComp_zero_eval (hmg a).1 hθ0) hf0,
          ← uniComp_assoc (hmg a).1 hθ0, (hmg a).2.2, uniComp_assoc hg0 hθ0,
          hθeq, ← uniComp_assoc hθ0 hf0])
  refine ⟨θ, ⟨hθ1 0, hθ_hom, hθeq, hθ_mod⟩, ?_⟩
  rintro θ' ⟨hθ'1, hθ'hom, hθ'eq, _⟩
  exact lubin_tate_unique g f (fun _ => 1) hθ'hom.1
    (fun i => by rw [Fin.eq_zero i]; exact hθ'1)
    (by rw [leftComp_uni_eq, rightComp_uni_eq hθ'hom.1 hf0]; exact hθ'eq)
    hθ0 hθ1 hθeq_raw

private lemma part3_cocycle {B : LTBase R}
    (f g h : FrobSeries B) (θ_fg θ_gh θ_fh θ_gf θ_ff : FPS R 1)
    (hfg0 : θ_fg 0 = 0) (hfg1 : θ_fg (unitIdx 0) = 1)
    (hfg_eq : uniComp (ofUni g.coeff) θ_fg = uniComp θ_fg (ofUni f.coeff))
    (hgh0 : θ_gh 0 = 0) (hgh1 : θ_gh (unitIdx 0) = 1)
    (hgh_eq : uniComp (ofUni h.coeff) θ_gh = uniComp θ_gh (ofUni g.coeff))
    (hfh0 : θ_fh 0 = 0) (hfh1 : θ_fh (unitIdx 0) = 1)
    (hfh_eq : uniComp (ofUni h.coeff) θ_fh = uniComp θ_fh (ofUni f.coeff))
    (hgf0 : θ_gf 0 = 0) (hgf1 : θ_gf (unitIdx 0) = 1)
    (hgf_eq : uniComp (ofUni f.coeff) θ_gf = uniComp θ_gf (ofUni g.coeff))
    (hff0 : θ_ff 0 = 0) (hff1 : θ_ff (unitIdx 0) = 1)
    (hff_eq : uniComp (ofUni f.coeff) θ_ff = uniComp θ_ff (ofUni f.coeff)) :
    θ_ff = fpsVar 0 ∧ uniComp θ_gh θ_fg = θ_fh ∧ uniComp θ_gf θ_fg = fpsVar 0 := by
  have hf0 : ofUni f.coeff 0 = 0 := f.coeff_zero
  have hg0 : ofUni g.coeff 0 = 0 := g.coeff_zero
  have hvar0 : (fpsVar (0 : Fin 1) : FPS R 1) 0 = 0 := by simp [fpsVar, Ne.symm (unitIdx_ne_zero 0)]
  have hvar1 : (fpsVar (0 : Fin 1) : FPS R 1) (unitIdx 0) = 1 := by simp [fpsVar]
  have hid_eq : uniComp (ofUni f.coeff) (fpsVar 0) = uniComp (fpsVar 0) (ofUni f.coeff) := by
    have hfun : (fun _ : Fin 1 => (fpsVar (0 : Fin 1) : FPS R 1)) = fun i => fpsVar i :=
      funext (fun i => by rw [Fin.eq_zero i])
    rw [uniComp, hfun, fpsComp_var_right, uniComp, fpsComp_var_left 0 (fun _ => hf0)]
  refine ⟨?_, ?_, ?_⟩
  · exact lubin_tate_unique f f (fun _ => 1) hff0 (fun i => by rw [Fin.eq_zero i]; exact hff1)
      (by rw [leftComp_uni_eq, rightComp_uni_eq hff0 hf0]; exact hff_eq)
      hvar0 (fun i => by rw [Fin.eq_zero i]; exact hvar1)
      (by rw [leftComp_uni_eq, rightComp_uni_eq hvar0 hf0]; exact hid_eq)
  · exact lubin_tate_unique h f (fun _ => 1)
      (uniComp_zero_eval hgh0 hfg0)
      (fun i => by rw [Fin.eq_zero i, uniComp_unitIdx_eval hgh0 hfg0, hgh1, hfg1, mul_one])
      (by
        rw [leftComp_uni_eq, rightComp_uni_eq (uniComp_zero_eval hgh0 hfg0) hf0,
          ← uniComp_assoc hgh0 hfg0, hgh_eq, uniComp_assoc hg0 hfg0,
          hfg_eq, ← uniComp_assoc hfg0 hf0])
      hfh0 (fun i => by rw [Fin.eq_zero i]; exact hfh1)
      (by rw [leftComp_uni_eq, rightComp_uni_eq hfh0 hf0]; exact hfh_eq)
  · exact lubin_tate_unique f f (fun _ => 1)
      (uniComp_zero_eval hgf0 hfg0)
      (fun i => by rw [Fin.eq_zero i, uniComp_unitIdx_eval hgf0 hfg0, hgf1, hfg1, mul_one])
      (by
        rw [leftComp_uni_eq, rightComp_uni_eq (uniComp_zero_eval hgf0 hfg0) hf0,
          ← uniComp_assoc hgf0 hfg0, hgf_eq, uniComp_assoc hg0 hfg0,
          hfg_eq, ← uniComp_assoc hfg0 hf0])
      hvar0 (fun i => by rw [Fin.eq_zero i]; exact hvar1)
      (by rw [leftComp_uni_eq, rightComp_uni_eq hvar0 hf0]; exact hid_eq)

end Helpers

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_293584.main := by
  open OMA in
  intro R _ B
  exact ⟨part1_fundamental, part2_formal_group, part3_canonical_iso, part3_cocycle⟩
