import OMAStatements.S_mo_263852
import Mathlib

-- Problem: mo-263852
-- Upstream: https://mathoverflow.net/questions/263852
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_263852
open OMA.S_mo_263852

lemma coords {A G I : Type} [AddCommGroup G] [Fintype I] {n : ℕ}
    {a : A → A → A} (h : Fintype.card I = n)
    (f : A → I → G) (b : (I → G) → A)
    (l : ∀ x, b (f x) = x) (r : ∀ y, f (b y) = y)
    (p : ∀ x y i, f (a x y) i = f x i + f y i) :
    Nonempty (AddBijection A (Fin n → G) a vecFunAdd) := by
  let e := Fintype.equivFinOfCardEq h
  refine ⟨⟨fun x i => f x (e.symm i), fun y => b (fun i => y (e i)), ?_, ?_, ?_⟩⟩
  · intro x
    simpa using l x
  · intro y
    funext i
    rw [r, e.apply_symm_apply]
  · intro x y
    exact funext fun i => p x y (e.symm i)

lemma sums (n : ℕ) (f : Fin n → ℕ) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc f]; rfl

variable {e m : ℕ} {G : Type} [AddCommGroup G]
abbrev Idx (e m k : ℕ) := Fin e × (Σ j : Fin m, Fin (j.val + k))

def symBack (y : Idx e m 1 → G) : SymTuple e m G :=
  ⟨fun v i j => if h : i.val ≤ j.val then y (v, ⟨j, ⟨i.val, by omega⟩⟩)
    else y (v, ⟨i, ⟨j.val, by omega⟩⟩), by
    intro v i j
    rcases lt_trichotomy i.val j.val with h|h|h
    · simp [h.le, Nat.not_le.mpr h]
    · rw [Fin.ext h]
    · simp [h.le, Nat.not_le.mpr h]⟩

def skewBack (y : Idx e m 0 → G) : SkewTuple e m G :=
  ⟨fun v i j => if h : i.val < j.val then y (v, ⟨j, ⟨i.val, by omega⟩⟩)
    else if h : j.val < i.val then -y (v, ⟨i, ⟨j.val, by omega⟩⟩) else 0, by
    constructor
    · intro v i j
      rcases lt_trichotomy i.val j.val with h|h|h
      · simp [h, h.not_gt]
      · simp [h]
      · simp [h, h.not_gt]
    · intro v i
      simp⟩

lemma sym (e m : ℕ) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (SymTuple e m G) (Fin (e * (m * (m + 1) / 2)) → G)
        symTupleAdd vecFunAdd) := by
  refine coords (I := Idx e m 1) ?_
    (fun x z => x.val z.1 ⟨z.2.2.val, by have := z.2.1.isLt; have := z.2.2.isLt; omega⟩ z.2.1)
    symBack ?_ ?_ (by intros; rfl)
  · simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
    rw [Fin.sum_univ_eq_sum_range (fun i => i + 1)]
    have h := Finset.sum_range_id (m + 1)
    rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_sub_cancel, Nat.mul_comm (m + 1)] at h
    rw [h]
  · intro x
    apply Subtype.ext
    funext v i j
    simp only [symBack]
    split
    · rfl
    · exact x.property v j i
  · intro y
    funext ⟨v,j,i⟩
    simp only [symBack, dif_pos (Nat.le_of_lt_succ i.isLt)]

lemma skew (e m : ℕ) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (SkewTuple e m G) (Fin (e * (m * (m - 1) / 2)) → G)
        skewTupleAdd vecFunAdd) := by
  refine coords (I := Idx e m 0) ?_
    (fun x z => x.val z.1 ⟨z.2.2.val, by have := z.2.1.isLt; have := z.2.2.isLt; omega⟩ z.2.1)
    skewBack ?_ ?_ (by intros; rfl)
  · simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma, Nat.add_zero]
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
  · intro x
    apply Subtype.ext
    funext v i j
    simp only [skewBack]
    split
    · rfl
    · split
      · exact (x.property.1 v i j).symm
      · have : i = j := by omega
        subst j
        exact (x.property.2 v i).symm
  · intro y
    funext ⟨v,j,i⟩
    simp only [skewBack, dif_pos (show i.val < j.val from i.isLt)]

lemma rect (e : ℕ) (r s : Fin e → ℕ) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (RectTuple e r s G) (Fin (sumFin e (fun v => r v * s v)) → G)
        rectTupleAdd vecFunAdd) := by
  refine coords (I := Σ v, Fin (r v) × Fin (s v)) ?_
    (fun x z => x z.1 z.2.1 z.2.2) (fun y v i j => y ⟨v,i,j⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)
  simp [sums, Fintype.card_sigma]

lemma bound {n : ℕ} (r s : Fin e → ℕ) (h : ∀ i, r i + s i = n) :
    sumFin e (fun i => r i * s i) ≤ e * (n * n / 4) := by
  rw [sums]
  calc
    _ ≤ ∑ _i : Fin e, n * n / 4 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 4), ← h i]
      nlinarith [sq_nonneg ((r i : ℤ) - s i)]
    _ = _ := by simp

lemma balanced (n : ℕ) : n / 2 * (n - n / 2) = n * n / 4 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
  rcases hk with h|h
  · rw [show n / 2 = k by omega, show n - k = k by omega, h,
      show 2*k*(2*k) = 4*(k*k) by ring]
    omega
  · rw [show n / 2 = k by omega, show n - k = k+1 by omega, h,
      show (2*k+1)*(2*k+1) = 4*(k*(k+1))+1 by ring]
    omega

lemma strict {g t : ℕ} (hm : m < g) (he : e*m ≤ g) (ht : t ≤ m+1) :
    e * (m*t/2) < g*(g+1)/2 := by
  have h : e * (m*t/2) * 2 ≤ g*g := by
    calc
      _ = e * (m*t/2 * 2) := by ring
      _ ≤ e * (m*t) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = e*m*t := by ring
      _ ≤ _ := Nat.mul_le_mul he (by omega)
  rw [Nat.mul_add, Nat.mul_one]
  by_cases hg : g = 1
  · subst g
    have : m = 0 := by omega
    simp [this]
  omega

lemma positive (he : 1 ≤ e) (hm : 1 ≤ m) : e * (m*(m+1)/2) ≠ 0 := by
  have : 2 ≤ m*(m+1) := by nlinarith
  exact Nat.mul_ne_zero (by omega) (by omega)

lemma scale {a g : ℕ} (hg : 1 ≤ g) (ha : 1 ≤ a) (hd : a ∣ g) :
    1 ≤ g/a ∧ a*(g/a) = g := by
  have h := Nat.mul_div_cancel' hd
  exact ⟨(Nat.le_div_iff_mul_le ha).2 (by simpa using Nat.le_of_dvd hg hd), h⟩

lemma halfSize {g : ℕ} (he : 1 ≤ e) (hm : 1 ≤ m) (h : 2*e*m = g) :
    m < g ∧ e*m ≤ g := by
  have : m ≤ e*m := by nlinarith
  rw [mul_assoc] at h
  omega

end OMA.Aux_mo_263852

open OMA.S_mo_263852 OMA.Aux_mo_263852

theorem OMA.solution : type_of% @OMA.S_mo_263852.main := by
  refine ⟨sym, skew, rect, ?_, ?_⟩
  · intro e d m _ _ _ g
    refine ⟨fun r s h => bound r s h, ?_⟩
    refine ⟨fun _ => m*d/2, fun _ => m*d - m*d/2, fun _ => by dsimp; omega, ?_⟩
    simp [pelDim, sums, balanced]
  intro P g hv
  obtain ⟨hg, hv⟩ := hv
  cases P with
  | typeI e =>
    obtain ⟨he,hd⟩ := hv
    obtain ⟨hm,h⟩ := scale hg he hd
    by_cases h1 : e = 1
    · subst e
      have hp := positive (e := 1) (m := g) le_rfl hg
      simp only [one_mul] at hp
      simp [pelDim, isRigidDatum, hp]
    have hl : g/e < g := by nlinarith [show 2 ≤ e by omega]
    have hs := strict hl h.le (le_refl (g/e+1))
    simp [pelDim, isRigidDatum, hs.le, hs.ne, h1, positive he hm]
  | typeII e =>
    obtain ⟨he,hd⟩ := hv
    obtain ⟨hm,h⟩ := scale hg (a := 2*e) (by omega) hd
    obtain ⟨hl,hu⟩ := halfSize he hm h
    have hs := strict hl hu (le_refl (g/(2*e)+1))
    simp [pelDim, isRigidDatum, hs.le, hs.ne, positive he hm]
  | typeIII e =>
    obtain ⟨he,hd⟩ := hv
    obtain ⟨hm,h⟩ := scale hg (a := 2*e) (by omega) hd
    obtain ⟨hl,hu⟩ := halfSize he hm h
    let m := g/(2*e)
    have hs := strict hl hu (t := m-1) (by omega)
    refine ⟨hs.le, iff_of_false hs.ne (by simp), ?_⟩
    change e * (m*(m-1)/2) = 0 ↔ g = 2*e
    change 2*e*m = g at h
    by_cases h1 : m = 1
    · simp [h1] at h
      simp [h1, h.symm]
    have hm2 : 2 ≤ m := by omega
    have h2 : 2 ≤ m*(m-1) := by
      simpa using Nat.mul_le_mul hm2 (show 1 ≤ m-1 by omega)
    exact iff_of_false (Nat.mul_ne_zero (by omega) (by omega)) (by nlinarith)
  | typeIV e d r s =>
    obtain ⟨he,hd,hdiv,hr⟩ := hv
    let m := g/(e*d*d)
    have ha : 1 ≤ e*d*d := by exact Nat.mul_pos (Nat.mul_pos he hd) hd
    obtain ⟨hm,h⟩ := scale hg ha hdiv
    let n := m*d
    have hen : e*n ≤ g := by
      calc
        _ ≤ e*n*d := Nat.le_mul_of_pos_right _ hd
        _ = e*d*d*m := by unfold n; ring
        _ = _ := h
    have hn : n ≤ g := le_trans (Nat.le_mul_of_pos_left _ he) hen
    have hb : e*(n*n/4)*4 ≤ g*g := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left e (Nat.div_mul_le_self (n*n) 4)).trans
        (by rw [← mul_assoc]; exact Nat.mul_le_mul hen hn)
    have hs : sumFin e (fun i => r i * s i) < g*(g+1)/2 := by
      apply lt_of_le_of_lt (bound r s hr)
      change e*(n*n/4) < _
      rw [Nat.mul_add, Nat.mul_one]
      have : 1 ≤ g*g := Nat.mul_pos hg hg
      omega
    refine ⟨hs.le, iff_of_false hs.ne (by simp), ?_⟩
    simp [pelDim, isRigidDatum, sums, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Nat.zero_le (r i * s i))]
