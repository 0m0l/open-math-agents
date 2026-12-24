import OMAStatements.S_mo_324399
import Mathlib

-- Problem: mo-324399
-- Upstream: https://mathoverflow.net/questions/324399
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_324399
open OMA.S_mo_324399
variable {m n : ℕ}

lemma scale (x : Fin m → ℝ) (a : ℝ) :
    normSq (fun i => a * x i) = a^2 * normSq x := by
  unfold normSq dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

lemma sub (x y : Fin m → ℝ) (a : ℝ) :
    normSq (fun i => a * x i - y i) =
      a^2 * normSq x - 2*a*dot x y + normSq y := by
  unfold normSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

lemma zero_iff (x : Fin m → ℝ) : normSq x = 0 ↔ x = fun _ => 0 := by
  constructor
  · intro h
    funext i
    have le : x i * x i ≤ normSq x :=
      Finset.single_le_sum (f := fun j => x j * x j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    nlinarith
  · rintro rfl
    simp [normSq, dot]

noncomputable def reflMap (x y : Fin m → ℝ) := fun i => 2 * dot x y * x i - y i

lemma unitMap (x y : Fin m → ℝ) (hx : normSq x = 1) (hy : normSq y = 1) :
    normSq (reflMap x y) = 1 := by
  unfold reflMap
  rw [sub, hx, hy]
  ring

noncomputable def normalizeV (x : Fin m → ℝ) := fun i => x i / Real.sqrt (normSq x)

lemma unitV (x : Fin m → ℝ) (h : x ≠ fun _ => 0) : normSq (normalizeV x) = 1 := by
  have hn : 0 ≤ normSq x := by unfold normSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  unfold normalizeV
  simp only [div_eq_inv_mul]
  rw [scale, inv_pow, Real.sq_sqrt hn, inv_mul_cancel₀ (mt (zero_iff x).mp h)]

noncomputable def hopf (p : (Fin m → ℝ) × (Fin m → ℝ)) :=
  (fun i => 2 * Real.sqrt (normSq p.1) * Real.sqrt (normSq p.2) *
    reflMap (normalizeV p.1) (normalizeV p.2) i, normSq p.1 - normSq p.2)

lemma first (x y : Fin m → ℝ) :
    normSq (hopf (x,y)).1 = 4 * normSq x * normSq y := by
  change normSq (fun i => 2 * Real.sqrt (normSq x) * Real.sqrt (normSq y) *
    reflMap (normalizeV x) (normalizeV y) i) = _
  rw [scale, mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ normSq x from
    by unfold normSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _), Real.sq_sqrt (show 0 ≤ normSq y from
    by unfold normSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
  by_cases hx : x = fun _ => 0
  · rw [(zero_iff x).mpr hx]
    ring
  by_cases hy : y = fun _ => 0
  · rw [(zero_iff y).mpr hy]
    ring
  rw [unitMap _ _ (unitV x hx) (unitV y hy)]
  ring

lemma coord (x : Fin (2*n) → ℝ) (k : Fin (2*n)) (hk : k.val = 0) :
    dot x (basisZero n) = x k := by
  unfold dot
  rw [Finset.sum_eq_single k]
  · simp [basisZero, hk]
  · intro i _ hi
    simp [basisZero, show i.val ≠ 0 from fun h => hi (Fin.ext (h.trans hk.symm))]
  · simp

lemma symmDot (x y : Fin m → ℝ) : dot x y = dot y x := by
  simp [dot, mul_comm]

lemma dist (x e : Fin m → ℝ) (hx : normSq x = 1) (he : normSq e = 1) :
    normSq (fun i => x i - e i) = 2 - 2 * dot x e := by
  have h := sub x e 1
  simp only [one_mul, hx, he] at h
  rw [h]
  ring

lemma plusDist (x e : Fin m → ℝ) (hx : normSq x = 1) (he : normSq e = 1) :
    normSq (fun i => x i + e i) = 2 + 2 * dot x e := by
  have h := sub x e (-1)
  have eq : (fun i => -1 * x i - e i) = (fun i => -1 * (x i + e i)) := by
    funext i
    ring
  rw [eq, scale, hx, he] at h
  linarith

lemma tang (x : Fin (2*n) → ℝ) (a : ℝ) (i : Fin (2*n)) :
    tangentProj (fun j => x j + a * basisZero n j) i =
      x i - dot x (basisZero n) * basisZero n i := by
  by_cases h : i.val = 0
  · rw [coord x i h]
    simp [tangentProj, basisZero, h]
  · simp [tangentProj, basisZero, h]

lemma rightSlice (hn : 1 ≤ n) (x : Fin (2*n) → ℝ) (hx : normSq x = 1) :
    reflMap x (basisZero n) = basisZero n ↔
      x = basisZero n ∨ x = fun i => -basisZero n i := by
  let k : Fin (2*n) := ⟨0, by omega⟩
  have he : normSq (basisZero n) = 1 := (coord (basisZero n) k rfl).trans (by simp [basisZero, k])
  constructor
  · intro h
    have hh := congrFun h k
    unfold reflMap at hh
    rw [coord x k rfl, show basisZero n k = 1 by simp [basisZero, k]] at hh
    have ha : x k = 1 ∨ x k = -1 := by
      have hp : (x k - 1) * (x k + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hp with h1 | h1
      · left; linarith
      · right; linarith
    rcases ha with h1 | h1
    · left
      have hz := dist _ _ hx he
      rw [coord x k rfl, h1] at hz
      norm_num at hz
      exact funext fun i => sub_eq_zero.mp (congrFun ((zero_iff _).mp hz) i)
    · right
      have hz := plusDist _ _ hx he
      rw [coord x k rfl, h1] at hz
      norm_num at hz
      exact funext fun i => eq_neg_of_add_eq_zero_left (congrFun ((zero_iff _).mp hz) i)
  · rintro (rfl | rfl) <;> funext i <;> unfold reflMap <;>
      rw [coord _ k rfl] <;> simp [basisZero, k] <;> split <;> norm_num

end OMA.Aux_mo_324399

open OMA.S_mo_324399 OMA.Aux_mo_324399

theorem OMA.solution : type_of% @OMA.S_mo_324399.main := by
  intro n hn
  let e := basisZero n
  have he : normSq e = 1 := (coord e ⟨0, by omega⟩ rfl).trans (by simp [e, basisZero])
  refine ⟨reflMap, hopf, 2, -2, -1, unitMap, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num,
    ⟨1, ?_⟩, rightSlice hn, by norm_num, by norm_num, ⟨4, ?_, ?_⟩, ?_⟩
  · intro x y h
    rw [first]
    change _ + (normSq x - normSq y)^2 = _
    rw [show normSq x = 1 - normSq y by linarith]
    ring
  · intro y hy
    simp [hopf, hy, (zero_iff (fun _ : Fin (2*n) => 0)).mpr rfl]
  · intro x hx
    simp [hopf, hx, (zero_iff (fun _ : Fin (2*n) => 0)).mpr rfl]
  · intros
    rfl
  · intro x y h
    rw [first]
    change _ + (normSq x - normSq y + 1)^2 = _ ∧ _ + (normSq x - normSq y - 1)^2 = _
    rw [show normSq x = 1 - normSq y by linarith]
    constructor <;> ring
  · intro y _
    let k : Fin (2*n) := ⟨0, by omega⟩
    constructor
    · intro h
      have hh := congrFun h k
      unfold reflMap at hh
      rw [symmDot, coord y k rfl, show basisZero n k = 1 by simp [basisZero, k]] at hh
      funext i
      have hi := congrFun h i
      unfold reflMap at hi
      rw [symmDot, coord y k rfl, show y k = 1 by linarith] at hi
      linarith
    · rintro rfl
      exact (rightSlice hn _ he).mpr (Or.inl rfl)
  · intro y hy
    have eq : (fun i => reflMap e y i - (e i + -1 * tangentProj (fun j => y j - e j) i)) =
        fun i => (dot y e - 1) * e i := by
      funext i
      have ht := tang (n := n) y (-1) i
      simp only [neg_one_mul, ← sub_eq_add_neg] at ht
      unfold reflMap e
      rw [ht, symmDot (basisZero n) y]
      ring
    rw [eq, scale, he, dist _ _ hy he]
    nlinarith [sq_nonneg (dot y e - 1)]
  · intro x hx
    have eq : (fun i => reflMap x e i - (e i + 2 * tangentProj (fun j => x j - e j) i)) =
        fun i => (2 * dot x e - 2) * (x i + e i) := by
      funext i
      have ht := tang (n := n) x (-1) i
      simp only [neg_one_mul, ← sub_eq_add_neg] at ht
      unfold reflMap e
      rw [ht]
      ring
    rw [eq, scale, plusDist _ _ hx he, dist _ _ hx he]
    have hb : 0 ≤ normSq (fun i => x i - e i) := by
      unfold normSq dot
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [dist _ _ hx he] at hb
    have bound := mul_le_mul_of_nonneg_left (show 2 + 2 * dot x e ≤ 4 by linarith) (sq_nonneg (2 * dot x e - 2))
    exact bound.trans_eq (by ring)
  · intro x hx
    have eq : (fun i => reflMap x e i - (e i + -2 * tangentProj (fun j => x j + e j) i)) =
        fun i => (2 * dot x e + 2) * (x i - e i) := by
      funext i
      have ht := tang (n := n) x 1 i
      simp only [one_mul] at ht
      unfold reflMap e
      rw [ht]
      ring
    rw [eq, scale, dist _ _ hx he, plusDist _ _ hx he]
    have hb : 0 ≤ normSq (fun i => x i + e i) := by
      unfold normSq dot
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [plusDist _ _ hx he] at hb
    have bound := mul_le_mul_of_nonneg_left (show 2 - 2 * dot x e ≤ 4 by linarith) (sq_nonneg (2 * dot x e + 2))
    exact bound.trans_eq (by ring)
  · have ho : Odd (2*n - 1) := ⟨n-1, by omega⟩
    have hp : (0 : ℝ) < 2 ^ (2*n - 1) := by positivity
    rw [ho.neg_pow, ho.neg_pow]
    norm_num [orientSign, hp, not_lt.mpr hp.le]
