import OMAStatements.S_mo_334883
import Mathlib

namespace OMA.P_mo_334883

open OMA.S_mo_334883

def consE (t m : ℕ) : Placement (t + 1) m ≃
    Σ f : Placement t m, {c : Fin m // c ≠ f.1 0} where
  toFun g := ⟨⟨Fin.tail g.1, fun i j h => g.2 i.succ j.succ (by simp [h])⟩,
    ⟨g.1 0, fun h => g.2 0 1 (by simp) (by simpa [Fin.tail] using h)⟩⟩
  invFun p := ⟨Fin.cons p.2.1 p.1.1, by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      have hj : j = 1 := Fin.ext (by simp [h])
      subst hj
      simpa using p.2.2
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        simp only [Fin.cons_succ]
        exact p.1.2 i j (by simpa using h)⟩
  left_inv g := by
    apply Subtype.ext
    simp
  right_inv p := by
    rcases p with ⟨⟨f, hf⟩, ⟨c, hc⟩⟩
    rfl

theorem card_ne (m : ℕ) (x : Fin m) : Fintype.card {c : Fin m // c ≠ x} = m - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

theorem card_pl (t m : ℕ) : Nat.card (Placement t m) = placementCount t m := by
  induction t with
  | zero =>
    have e : Placement 0 m ≃ (Fin 1 → Fin m) :=
      Equiv.subtypeUnivEquiv (fun f i j h => by omega)
    rw [Nat.card_congr e, Nat.card_fun]
    simp [placementCount]
  | succ t ih =>
    rw [Nat.card_congr (consE t m), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [card_ne, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ih, placementCount, placementCount, pow_succ]
    ring

theorem ws_eq {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) (f : Placement t m) :
    weightedSum ℓ a f = ∑ j, profile ℓ f j * a j := by
  simp only [weightedSum, profile, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem prof_sum {t m : ℕ} (ℓ : ℕ) (f : Placement t m) :
    ∑ j, profile ℓ f j = ∑ i, weight t ℓ i := by
  simp only [profile]
  rw [Finset.sum_comm]
  simp

theorem prof_abs {t m : ℕ} (ℓ : ℕ) (f : Placement t m) (j : Fin m) :
    |profile ℓ f j| ≤ ∑ i, |weight t ℓ i| := by
  unfold profile
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp

theorem positional : ∀ (m : ℕ) (c : Fin m → ℤ) (B : ℤ), (∀ j, |c j| < B) →
    ∑ j, c j * B ^ (j : ℕ) = 0 → ∀ j, c j = 0 := by
  intro m
  induction m with
  | zero => intro c B _ _ j; exact j.elim0
  | succ m ih =>
    intro c B hc hs
    have hB : 0 < B := lt_of_le_of_lt (abs_nonneg _) (hc 0)
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hs
    have hs' : c 0 = -(B * ∑ j : Fin m, c j.succ * B ^ (j : ℕ)) := by
      rw [Finset.mul_sum]
      have : ∑ x : Fin m, c x.succ * (B ^ (x : ℕ) * B) =
          ∑ i : Fin m, B * (c i.succ * B ^ (i : ℕ)) :=
        Finset.sum_congr rfl fun i _ => by ring
      linarith
    have h0 : c 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-(∑ j : Fin m, c j.succ * B ^ (j : ℕ)), by rw [hs']; ring⟩ (hc 0)
    have hrest : ∑ j : Fin m, c j.succ * B ^ (j : ℕ) = 0 := by
      rw [h0] at hs'
      have := hB.ne'
      have h2 : B * ∑ j : Fin m, c j.succ * B ^ (j : ℕ) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h this
      · exact h
    intro j
    induction j using Fin.cases with
    | zero => exact h0
    | succ j => exact ih (fun j => c j.succ) B (fun j => hc _) hrest j

def emb {t m q : ℕ} (h : m ≤ q) (f : Placement t m) : Placement t q :=
  ⟨fun i => Fin.castLE h (f.1 i), fun i j hij e => f.2 i j hij (Fin.castLE_injective h e)⟩

theorem restrict {t m q : ℕ} (ℓ : ℕ) (h : m ≤ q) (a : Fin q → ℤ)
    (ha : IsRuler (t := t) ℓ a) : IsRuler (t := t) ℓ (a ∘ Fin.castLE h) := by
  constructor
  · intro x y hxy
    apply ha.1
    exact hxy
  intro f g hfg
  have : emb h f = emb h g := ha.2 hfg
  apply Subtype.ext
  funext i
  exact Fin.castLE_injective h (congr_fun (congrArg Subtype.val this) i)

theorem prof_inj {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) (ha : IsRuler (t := t) ℓ a) :
    Function.Injective (profile (t := t) (m := m) ℓ) := by
  intro f g h
  apply ha.2
  rw [ws_eq, ws_eq, h]

theorem construct {t m : ℕ} (ℓ : ℕ) (hm : 0 < m)
    (hinj : Function.Injective (profile (t := t) (m := m) ℓ)) :
    HasRulerInSpan t ℓ m (separatingBase t ℓ ^ (m - 1) - 1) := by
  set B := separatingBase t ℓ with hBdef
  have hB2 : 2 ≤ B := by simp [hBdef, separatingBase]
  have hpos : ∀ j : ℕ, 1 ≤ B ^ j := fun j => Nat.one_le_pow _ _ (by omega)
  refine ⟨fun j => ⟨B ^ (j : ℕ) - 1, ?_⟩, ?_, ?_⟩
  · have : B ^ (j : ℕ) ≤ B ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hpos (m - 1)
    omega
  · intro x y hxy
    have : B ^ (x : ℕ) ≤ B ^ (y : ℕ) := Nat.pow_le_pow_right (by omega) hxy
    simp only
    omega
  · intro f g hfg
    apply hinj
    funext j
    have key : ∀ f : Placement t m, weightedSum ℓ (fun i : Fin m => ((B ^ (i : ℕ) - 1 : ℕ) : ℤ)) f
        = ∑ j, profile ℓ f j * (B : ℤ) ^ (j : ℕ) - ∑ i, weight t ℓ i := by
      intro f
      rw [ws_eq, ← prof_sum ℓ f, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sub (hpos _)]
      push_cast
      ring
    simp only at hfg
    rw [key, key] at hfg
    have hz : ∑ j, (profile ℓ f j - profile ℓ g j) * (B : ℤ) ^ (j : ℕ) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    have hBz : (B : ℤ) = 2 * ∑ i, |weight t ℓ i| + 2 := by
      simp [hBdef, separatingBase]
    have := positional m (fun j => profile ℓ f j - profile ℓ g j) B (fun j => by
      have h1 := prof_abs ℓ f j
      have h2 := prof_abs ℓ g j
      have h3 := abs_sub (profile ℓ f j) (profile ℓ g j)
      rw [hBz]; linarith) hz j
    linarith

theorem exists_m (t d : ℕ) : ∃ m, 0 < m ∧ d ≤ placementCount t m := by
  refine ⟨d + 2, by omega, ?_⟩
  unfold placementCount
  have : 1 ≤ (d + 2 - 1) ^ t := Nat.one_le_pow _ _ (by omega)
  nlinarith

end OMA.P_mo_334883

open OMA.S_mo_334883 OMA.P_mo_334883 in
theorem OMA.solution : type_of% @OMA.S_mo_334883.main := by
  intro t ℓ d _
  refine ⟨card_pl t, ?_⟩
  classical
  let m := Nat.find (exists_m t d)
  have hm : 0 < m ∧ d ≤ placementCount t m := Nat.find_spec (exists_m t d)
  have hmin : ∀ q, 0 < q → d ≤ placementCount t q → m ≤ q :=
    fun q hq hd => Nat.find_min' (exists_m t d) ⟨hq, hd⟩
  refine ⟨m, ⟨hm.1, hm.2, hmin⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨q, a, hq, hdq, ha⟩
    exact prof_inj ℓ _ (restrict ℓ (hmin q hq hdq) a ha)
  · intro hinj
    obtain ⟨a, ha⟩ := construct ℓ hm.1 hinj
    exact ⟨m, _, hm.1, hm.2, ha⟩
  · intro hinj
    have hex : ∃ s, HasRulerInSpan t ℓ m s := ⟨_, construct ℓ hm.1 hinj⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (construct ℓ hm.1 hinj), Nat.find_spec hex, ?_⟩
    rintro q s' hq hdq ⟨a, ha⟩
    apply Nat.find_min' hex
    exact ⟨a ∘ Fin.castLE (hmin q hq hdq), restrict ℓ (hmin q hq hdq) _ ha⟩
