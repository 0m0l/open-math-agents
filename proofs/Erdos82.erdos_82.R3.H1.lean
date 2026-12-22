import OMAReductions.R_Erdos82_erdos_82_R3
import Mathlib

-- Polynomial nearly-regular induced subgraph (Alon-Krivelevich-Sudakov 2008, Theorem 1.2).
-- Own proof: sparse case by a greedy independent set; dense case takes a maximizer of
-- E(W) / |W| ^ (2 - g), drops the high-degree vertices and peels low-degree ones
-- (in the style of AKS 2008, Lemma 2.5).

namespace OMA.P_E82R3H1

open Finset
open scoped Classical

section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- degree inside `W` -/
noncomputable def dg (W : Finset V) (v : V) : ℕ := (W.filter (fun w => G.Adj v w)).card

/-- twice the number of edges inside `W` -/
noncomputable def E2 (W : Finset V) : ℕ := ∑ v ∈ W, dg G W v

theorem dg_mono {S W : Finset V} (h : S ⊆ W) (v : V) : dg G S v ≤ dg G W v :=
  card_le_card (filter_subset_filter _ h)

theorem dg_le (W : Finset V) (v : V) : dg G W v ≤ W.card := card_le_card (filter_subset _ _)

theorem E2_le (W : Finset V) : E2 G W ≤ W.card * W.card := by
  unfold E2
  calc ∑ v ∈ W, dg G W v ≤ ∑ _v ∈ W, W.card := sum_le_sum fun v _ => dg_le G W v
    _ = W.card * W.card := by rw [sum_const, smul_eq_mul]

theorem dg_erase {S : Finset V} {v u : V} (hv : v ∈ S) :
    dg G S u = dg G (S.erase v) u + (if G.Adj u v then 1 else 0) := by
  unfold dg
  conv_lhs => rw [← insert_erase hv]
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · exact (add_zero _).symm

theorem E2_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    E2 G (S.erase v) + 2 * dg G S v = E2 G S := by
  unfold E2
  rw [← add_sum_erase S _ hv]
  have h1 : ∑ u ∈ S.erase v, dg G S u = ∑ u ∈ S.erase v, dg G (S.erase v) u +
      ∑ u ∈ S.erase v, (if G.Adj u v then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => dg_erase G hv
  have h2 : ∑ u ∈ S.erase v, (if G.Adj u v then 1 else 0) = dg G S v := by
    rw [← card_filter]
    unfold dg
    congr 1
    ext u
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hu⟩, h⟩
      exact ⟨hu, h.symm⟩
    · rintro ⟨hu, h⟩
      exact ⟨⟨(G.ne_of_adj h).symm, hu⟩, h.symm⟩
  rw [h1, h2]
  ring

theorem E2_sdiff (W U : Finset V) : E2 G W ≤ E2 G (W \ U) + 2 * ∑ u ∈ U, dg G W u := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [sum_insert ha, sdiff_insert]
    by_cases haW : a ∈ W \ U
    · have e := E2_erase G haW
      have hd : dg G (W \ U) a ≤ dg G W a := dg_mono G sdiff_subset a
      omega
    · rw [erase_eq_of_notMem haW]
      omega

theorem peel (θ : ℝ) : ∀ (T : ℕ) (S : Finset V), ∃ R ⊆ S,
    (E2 G S : ℝ) ≤ E2 G R + 2 * θ * (S \ R).card ∧ (S \ R).card ≤ T ∧
    ((S \ R).card = T ∨ ∀ v ∈ R, θ ≤ dg G R v) := by
  intro T
  induction T with
  | zero => intro S; exact ⟨S, subset_refl _, by simp, by simp, Or.inl (by simp)⟩
  | succ T ih =>
    intro S
    by_cases hall : ∀ v ∈ S, θ ≤ dg G S v
    · exact ⟨S, subset_refl _, by simp, by simp, Or.inr hall⟩
    push_neg at hall
    obtain ⟨v, hv, hlt⟩ := hall
    obtain ⟨R, hR, h1, h2, h3⟩ := ih (S.erase v)
    have hvR : v ∉ R := fun h => by
      have := hR h
      simp at this
    have hsd : S \ R = insert v (S.erase v \ R) := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨hx, hxR⟩
        by_cases hxv : x = v
        · left; exact hxv
        · right; exact ⟨⟨hxv, hx⟩, hxR⟩
      · rintro (rfl | ⟨⟨_, hx⟩, hxR⟩)
        · exact ⟨hv, hvR⟩
        · exact ⟨hx, hxR⟩
    have hc : (S \ R).card = (S.erase v \ R).card + 1 := by
      rw [hsd, card_insert_of_notMem (by simp)]
    have e := E2_erase G hv
    have e' : (E2 G S : ℝ) = E2 G (S.erase v) + 2 * dg G S v := by exact_mod_cast e.symm
    refine ⟨R, fun x hx => mem_of_mem_erase (hR hx), ?_, by omega, ?_⟩
    · rw [hc]
      push_cast
      linarith
    · rcases h3 with h3 | h3
      · left; omega
      · right; exact h3

theorem greedy (D : ℕ) : ∀ (n : ℕ) (S : Finset V), S.card = n → (∀ v ∈ S, dg G S v ≤ D) →
    ∃ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ S.card ≤ (D + 1) * I.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS hdeg
  rcases S.eq_empty_or_nonempty with h | ⟨v, hv⟩
  · exact ⟨∅, empty_subset _, by simp, by simp [h]⟩
  have hS'mem : ∀ y, y ∈ S \ insert v (S.filter (fun w => G.Adj v w)) ↔
      y ∈ S ∧ y ≠ v ∧ ¬ G.Adj v y := by
    intro y
    simp only [mem_sdiff, mem_insert, mem_filter]
    tauto
  have hsub : S \ insert v (S.filter (fun w => G.Adj v w)) ⊆ S := sdiff_subset
  have hlt : (S \ insert v (S.filter (fun w => G.Adj v w))).card < n := by
    rw [← hS]
    exact card_lt_card ⟨hsub, fun h => ((hS'mem v).mp (h hv)).2.1 rfl⟩
  have hcard : S.card ≤ (S \ insert v (S.filter (fun w => G.Adj v w))).card + (D + 1) := by
    have h1 := card_le_card_sdiff_add_card (s := S) (t := insert v (S.filter (fun w => G.Adj v w)))
    have h2 : (insert v (S.filter (fun w => G.Adj v w))).card ≤ D + 1 := by
      have := hdeg v hv
      unfold dg at this
      exact (card_insert_le _ _).trans (by omega)
    omega
  obtain ⟨I, hI, hind, hc⟩ := ih _ hlt _ rfl
    (fun u hu => (dg_mono G hsub u).trans (hdeg u (hsub hu)))
  have hvI : v ∉ I := fun h => ((hS'mem v).mp (hI h)).2.1 rfl
  refine ⟨insert v I, insert_subset hv (hI.trans hsub), ?_, ?_⟩
  · intro x hx y hy
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact G.irrefl
    · exact ((hS'mem y).mp (hI hy)).2.2
    · intro hxy
      exact ((hS'mem x).mp (hI hx)).2.2 hxy.symm
    · exact hind x hx y hy
  · rw [card_insert_of_notMem hvI]
    nlinarith

theorem bound_of_max (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (W R : Finset V)
    (hW : 0 < W.card) (hR0 : 0 < R.card)
    (hmax : (E2 G R : ℝ) / (R.card : ℝ) ^ (2 - γ) ≤ (E2 G W : ℝ) / (W.card : ℝ) ^ (2 - γ)) :
    (E2 G R : ℝ) ≤ E2 G W * ((R.card : ℝ) / W.card) *
      (1 + (1 - γ) * ((R.card : ℝ) / W.card - 1)) := by
  have hr : (0 : ℝ) < R.card := by exact_mod_cast hR0
  have hw : (0 : ℝ) < W.card := by exact_mod_cast hW
  have hx : (0 : ℝ) < (R.card : ℝ) / W.card := div_pos hr hw
  have h1 : (E2 G R : ℝ) ≤ E2 G W * ((R.card : ℝ) / W.card) ^ (2 - γ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hmax
    rw [Real.div_rpow hr.le hw.le, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  have h2 : ((R.card : ℝ) / W.card) ^ (2 - γ) =
      ((R.card : ℝ) / W.card) * ((R.card : ℝ) / W.card) ^ (1 - γ) := by
    rw [show (2 : ℝ) - γ = 1 + (1 - γ) by ring, Real.rpow_add hx, Real.rpow_one]
  have h3 : ((R.card : ℝ) / W.card) ^ (1 - γ) ≤ 1 + (1 - γ) * ((R.card : ℝ) / W.card - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := (R.card : ℝ) / W.card - 1)
      (by linarith) (p := 1 - γ) (by linarith) (by linarith)
    rw [show 1 + ((R.card : ℝ) / W.card - 1) = (R.card : ℝ) / W.card by ring] at this
    exact this
  have hE : (0 : ℝ) ≤ E2 G W := by positivity
  calc (E2 G R : ℝ) ≤ E2 G W * ((R.card : ℝ) / W.card) ^ (2 - γ) := h1
    _ = E2 G W * ((R.card : ℝ) / W.card) * ((R.card : ℝ) / W.card) ^ (1 - γ) := by
        rw [h2]; ring
    _ ≤ E2 G W * ((R.card : ℝ) / W.card) * (1 + (1 - γ) * ((R.card : ℝ) / W.card - 1)) := by
        apply mul_le_mul_of_nonneg_left h3
        positivity

end


theorem bound_poly {V : Type} [DecidableEq V] (G : SimpleGraph V) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (W R : Finset V) (hW : 0 < W.card)
    (hmax : 0 < R.card → (E2 G R : ℝ) / (R.card : ℝ) ^ (2 - γ) ≤
      (E2 G W : ℝ) / (W.card : ℝ) ^ (2 - γ)) :
    (E2 G R : ℝ) * (W.card : ℝ) ^ 2 ≤
      E2 G W * R.card * (γ * W.card + (1 - γ) * R.card) := by
  rcases Nat.eq_zero_or_pos R.card with h0 | h0
  · have : R = ∅ := card_eq_zero.mp h0
    subst this
    simp [E2]
  have h := bound_of_max G γ hγ0 hγ1 W R hW h0 (hmax h0)
  have hw : (0 : ℝ) < W.card := by exact_mod_cast hW
  have e : (E2 G W : ℝ) * ((R.card : ℝ) / W.card) * (1 + (1 - γ) * ((R.card : ℝ) / W.card - 1))
      * (W.card : ℝ) ^ 2 = E2 G W * R.card * (γ * W.card + (1 - γ) * R.card) := by
    field_simp
    ring
  calc (E2 G R : ℝ) * (W.card : ℝ) ^ 2 ≤ (E2 G W : ℝ) * ((R.card : ℝ) / W.card) *
        (1 + (1 - γ) * ((R.card : ℝ) / W.card - 1)) * (W.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := e

/-- the final numerical contradiction of the peeling step -/
theorem caseA_contra (η γ a t : ℝ) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hγ : γ = η ^ 3 / 100)
    (ha0 : 0 ≤ a) (ha : a ≤ η ^ 2 / 100) (ht1 : η / 2 ≤ t) (ht2 : t ≤ η / 2 + γ)
    (key : 1 - 2 * γ - 2 * a ≤ (1 - a - t) * (γ + (1 - γ) * (1 - a - t)) + 2 * (1 - η) * t) :
    False := by
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hγη : γ ≤ η ^ 2 / 800 := by
    rw [hγ]; nlinarith [sq_nonneg η]
  have e : (1 - a - t) * (γ + (1 - γ) * (1 - a - t)) =
      1 - (2 - γ) * (a + t) + (1 - γ) * (a + t) ^ 2 := by ring
  rw [e] at key
  have k2 : 2 * η * t ≤ 2 * γ + γ * (a + t) + (1 - γ) * (a + t) ^ 2 := by linarith
  have hs : a + t ≤ η * (51 / 100) := by
    have h1 : η ^ 2 / 100 ≤ η / 800 := by nlinarith
    have h2 : γ ≤ η / 6400 := by nlinarith
    linarith
  have hs0 : 0 ≤ a + t := by linarith
  have hsq : (a + t) ^ 2 ≤ (η * (51 / 100)) ^ 2 := pow_le_pow_left₀ hs0 hs 2
  have h3 : (1 - γ) * (a + t) ^ 2 ≤ (a + t) ^ 2 := by nlinarith [sq_nonneg (a + t)]
  have h4 : γ * (a + t) ≤ γ * η := by nlinarith
  have h5 : γ * η ≤ η ^ 2 / 6400 := by nlinarith
  have h6 : η ^ 2 ≤ 2 * η * t := by nlinarith
  nlinarith


theorem alg_P1 (Es w d E2R γ : ℝ) (hEs : 0 ≤ Es) (hγ0 : 0 ≤ γ)
    (hb : E2R * w ^ 2 ≤ Es * (w - 1) * (γ * w + (1 - γ) * (w - 1))) (he : E2R + 2 * d = Es) :
    Es * (2 * w - γ * w - 1) ≤ 2 * d * w ^ 2 := by
  have e : E2R = Es - 2 * d := by linarith
  rw [e] at hb
  nlinarith [mul_nonneg hγ0 hEs]

theorem alg_hu (Es w u η γ SU S1 : ℝ) (hEs : 0 < Es) (hw : 0 < w) (hu0 : 0 ≤ u) (hγ0 : 0 ≤ γ)
    (h1 : u * ((1 + η) * Es) ≤ w * SU) (h2 : (w - u) * (Es * (2 * w - γ * w - 1)) ≤ 2 * w ^ 2 * S1)
    (h3 : S1 + SU = Es) : 2 * u * η ≤ γ * w + 1 := by
  have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * w)
  have eSU : SU = Es - S1 := by linarith
  rw [eSU] at h1'
  have key : Es * (2 * w * u * η - γ * w ^ 2 - w + γ * w * u + u) ≤ 0 := by nlinarith
  have k2 : 2 * w * u * η - γ * w ^ 2 - w + γ * w * u + u ≤ 0 := by
    by_contra h
    push_neg at h
    have := mul_pos hEs h
    linarith
  have k3 : w * (2 * u * η) ≤ w * (γ * w + 1) := by
    nlinarith [mul_nonneg hγ0 (mul_nonneg hw.le hu0)]
  exact le_of_mul_le_mul_left k3 hw

theorem alg_SU (Es w u γ SU S1 : ℝ) (hEs : 0 < Es) (hw : 0 < w) (hu0 : 0 ≤ u) (hγ0 : 0 ≤ γ)
    (h2 : (w - u) * (Es * (2 * w - γ * w - 1)) ≤ 2 * w ^ 2 * S1)
    (h3 : S1 + SU = Es) : 2 * w ^ 2 * SU ≤ Es * (γ * w ^ 2 + w + 2 * w * u) := by
  have eSU : SU = Es - S1 := by linarith
  rw [eSU]
  nlinarith [mul_nonneg hEs.le hu0, mul_nonneg hEs.le (mul_nonneg hγ0 (mul_nonneg hw.le hu0))]

theorem alg_E1 (Es w u γ SU E1 : ℝ) (hw : 0 < w)
    (hSU : 2 * w ^ 2 * SU ≤ Es * (γ * w ^ 2 + w + 2 * w * u)) (h' : Es ≤ E1 + 2 * SU) :
    Es * (w ^ 2 - γ * w ^ 2 - w - 2 * w * u) ≤ w ^ 2 * E1 := by
  have := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ w ^ 2)
  nlinarith

theorem alg_comb (Es w u T η γ E1 E2R : ℝ) (hEs : 0 < Es) (hw : 0 < w)
    (hE1 : Es * (w ^ 2 - γ * w ^ 2 - w - 2 * w * u) ≤ w ^ 2 * E1)
    (hpe : E1 ≤ E2R + 2 * ((1 - η) * Es / w) * T)
    (hb : E2R * w ^ 2 ≤ Es * (w - u - T) * (γ * w + (1 - γ) * (w - u - T))) :
    w ^ 2 - γ * w ^ 2 - w - 2 * w * u ≤
      (w - u - T) * (γ * w + (1 - γ) * (w - u - T)) + 2 * (1 - η) * T * w := by
  have hθ : w ^ 2 * (2 * ((1 - η) * Es / w) * T) = Es * (2 * (1 - η) * T * w) := by
    field_simp
  have h4 := mul_le_mul_of_nonneg_left hpe (by positivity : (0 : ℝ) ≤ w ^ 2)
  have hcomb : Es * (w ^ 2 - γ * w ^ 2 - w - 2 * w * u) ≤
      Es * ((w - u - T) * (γ * w + (1 - γ) * (w - u - T)) + 2 * (1 - η) * T * w) := by
    nlinarith
  exact le_of_mul_le_mul_left hcomb hEs

theorem alg_norm (w u T η γ : ℝ) (hw : 0 < w) (hwγ : 1 ≤ γ * w)
    (h : w ^ 2 - γ * w ^ 2 - w - 2 * w * u ≤
      (w - u - T) * (γ * w + (1 - γ) * (w - u - T)) + 2 * (1 - η) * T * w) :
    1 - 2 * γ - 2 * (u / w) ≤ (1 - u / w - T / w) * (γ + (1 - γ) * (1 - u / w - T / w)) +
      2 * (1 - η) * (T / w) := by
  have hwγ' : w ≤ γ * w ^ 2 := by nlinarith
  have hw2 : 0 < w ^ 2 := by positivity
  have e1 : w ^ 2 * (1 - 2 * γ - 2 * (u / w)) = w ^ 2 - 2 * γ * w ^ 2 - 2 * w * u := by
    field_simp
  have e2 : w ^ 2 * ((1 - u / w - T / w) * (γ + (1 - γ) * (1 - u / w - T / w)) +
      2 * (1 - η) * (T / w)) =
      (w - u - T) * (γ * w + (1 - γ) * (w - u - T)) + 2 * (1 - η) * T * w := by
    field_simp
  have h3 : w ^ 2 * (1 - 2 * γ - 2 * (u / w)) ≤ w ^ 2 * ((1 - u / w - T / w) *
      (γ + (1 - γ) * (1 - u / w - T / w)) + 2 * (1 - η) * (T / w)) := by
    rw [e1, e2]; linarith
  exact le_of_mul_le_mul_left h3 hw2

theorem alg_size (w u T r η γ : ℝ) (hw : 0 < w) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hγη : γ ≤ η ^ 2 / 800) (hu2 : u ≤ η ^ 2 / 100 * w) (hT3 : T ≤ η * w / 2 + 1)
    (hwg : 1 ≤ γ * w) (hr : r = w - u - T) : w / 2 ≤ r := by
  have h1 : η ^ 2 / 100 ≤ η / 800 := by nlinarith
  have h2 : γ ≤ 1 / 51200 := by nlinarith
  have h3 : T ≤ η * w / 2 + γ * w := by linarith
  have h4 : η ^ 2 / 100 * w ≤ η / 800 * w := by nlinarith
  have h5 : γ * w ≤ w / 51200 := by nlinarith
  have h6 : η * w / 2 ≤ w / 16 := by nlinarith
  rw [hr]
  nlinarith

theorem alg_deg (q dx dWx dy w Es η : ℝ) (hq : 1 ≤ q) (hw : 0 < w) (hdx : dx ≤ dWx)
    (hx1 : w * dWx < (1 + η) * Es) (hdy : (1 - η) * Es ≤ dy * w)
    (hqη : q * (1 + η) ≤ (q + 1) * (1 - η)) (hEs : 0 < Es) : q * dx < (q + 1) * dy := by
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have h1 : w * (q * dx) ≤ q * (w * dWx) := by
    calc w * (q * dx) = (q * w) * dx := by ring
      _ ≤ (q * w) * dWx := mul_le_mul_of_nonneg_left hdx (mul_nonneg hq0 hw.le)
      _ = q * (w * dWx) := by ring
  have h2 : q * (w * dWx) < q * ((1 + η) * Es) := mul_lt_mul_of_pos_left hx1 (by linarith)
  have h3 : q * ((1 + η) * Es) ≤ (q + 1) * (1 - η) * Es := by
    calc q * ((1 + η) * Es) = (q * (1 + η)) * Es := by ring
      _ ≤ ((q + 1) * (1 - η)) * Es := mul_le_mul_of_nonneg_right hqη hEs.le
  have h4 : (q + 1) * (1 - η) * Es ≤ w * ((q + 1) * dy) := by
    calc (q + 1) * (1 - η) * Es = (q + 1) * ((1 - η) * Es) := by ring
      _ ≤ (q + 1) * (dy * w) := mul_le_mul_of_nonneg_left hdy (by linarith)
      _ = w * ((q + 1) * dy) := by ring
  have h5 : w * (q * dx) < w * ((q + 1) * dy) := by linarith
  exact lt_of_mul_lt_mul_left h5 hw.le

theorem sparse_case (q : ℕ) (hq : 1 ≤ q) (η γ : ℝ) (hη : η = 1 / (4 * ((q : ℝ) + 1)))
    (hγ : γ = η ^ 3 / 100) (n : ℕ) (hn6 : 6 ≤ (n : ℝ) ^ (γ / 4))
    (hng : 1 / γ ≤ (n : ℝ) ^ ((1 : ℝ) / 2)) (hn2 : 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4))
    (G : SimpleGraph (Fin n)) (hq1 : (1 : ℝ) ≤ q) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hγ0 : 0 < γ)
    (hγη : γ ≤ η ^ 2 / 800) (hγ1 : γ ≤ 1 / 2) (hn0 : 0 < n) (hnpos : (0 : ℝ) < n)
    (hn1 : (1 : ℝ) ≤ n)
    (hsp : (E2 G univ : ℝ) ≤ (n : ℝ) ^ (2 - γ / 2)) :
    ∃ U : Finset (Fin n), (n : ℝ) ^ (γ / 4) ≤ U.card ∧
      ∀ u ∈ U, ∀ v ∈ U, q * dg G U u ≤ (q + 1) * dg G U v := by
    obtain ⟨L, hL⟩ : ∃ L : Finset (Fin n),
        L = univ.filter (fun v => n * dg G univ v ≤ 2 * E2 G univ) := ⟨_, rfl⟩
    have hLc : n ≤ 2 * L.card := by
      have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun v => n * dg G univ v ≤ 2 * E2 G univ)
      rw [card_univ, Fintype.card_fin] at hsplit
      obtain ⟨c, hc⟩ : ∃ c,
          c = (univ.filter (fun v => ¬ (n * dg G univ v ≤ 2 * E2 G univ))).card := ⟨_, rfl⟩
      have e1 : c * (2 * E2 G univ + 1) ≤ n * E2 G univ := by
        calc c * (2 * E2 G univ + 1)
            = ∑ _v ∈ univ.filter (fun v => ¬ (n * dg G univ v ≤ 2 * E2 G univ)),
                (2 * E2 G univ + 1) := by rw [sum_const, smul_eq_mul, hc]
          _ ≤ ∑ v ∈ univ.filter (fun v => ¬ (n * dg G univ v ≤ 2 * E2 G univ)),
                n * dg G univ v := by
              apply sum_le_sum
              intro v hv
              have := (mem_filter.mp hv).2
              omega
          _ ≤ ∑ v, n * dg G univ v := sum_le_sum_of_subset (filter_subset _ _)
          _ = n * E2 G univ := by rw [← mul_sum]; rfl
      have h2c : 2 * c ≤ n := by
        by_contra h
        push_neg at h
        have h' : (n + 1) * E2 G univ ≤ 2 * c * E2 G univ := Nat.mul_le_mul_right _ h
        nlinarith
      rw [hL]
      omega
    have hdeg : ∀ v ∈ L, dg G L v ≤ 2 * E2 G univ / n := by
      intro v hv
      rw [hL] at hv
      have h1 := (mem_filter.mp hv).2
      have h2 : dg G L v ≤ dg G univ v := dg_mono G (subset_univ _) v
      exact h2.trans ((Nat.le_div_iff_mul_le hn0).mpr (by rw [mul_comm]; exact h1))
    obtain ⟨I, -, hind, hIc⟩ := greedy G (2 * E2 G univ / n) L.card L rfl hdeg
    refine ⟨I, ?_, ?_⟩
    · have hD : ((2 * E2 G univ / n : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - γ / 2) := by
        have h1 : ((2 * E2 G univ / n : ℕ) : ℝ) ≤ ((2 * E2 G univ : ℕ) : ℝ) / n :=
          Nat.cast_div_le
        have h2 : (n : ℝ) ^ (2 - γ / 2) = n * (n : ℝ) ^ (1 - γ / 2) := by
          rw [show (2 : ℝ) - γ / 2 = 1 + (1 - γ / 2) by ring, Real.rpow_add hnpos,
            Real.rpow_one]
        rw [le_div_iff₀ hnpos] at h1
        push_cast at h1
        have hp : (0 : ℝ) < (n : ℝ) ^ (1 - γ / 2) := by positivity
        have h3 : ((2 * E2 G univ / n : ℕ) : ℝ) * n ≤ 2 * n * (n : ℝ) ^ (1 - γ / 2) := by
          rw [h2] at hsp; linarith
        have h4 : ((2 * E2 G univ / n : ℕ) : ℝ) * n ≤ (2 * (n : ℝ) ^ (1 - γ / 2)) * n := by
          linarith
        exact le_of_mul_le_mul_right h4 hnpos
      have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - γ / 2) := Real.one_le_rpow hn1 (by linarith)
      have hLr : (n : ℝ) ≤ 2 * L.card := by exact_mod_cast hLc
      have hIr : (L.card : ℝ) ≤ (((2 * E2 G univ / n : ℕ) : ℝ) + 1) * I.card := by
        exact_mod_cast hIc
      have hI0 : (0 : ℝ) ≤ I.card := by positivity
      have hmain : (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 - γ / 2) * I.card := by nlinarith
      have hsplit : (n : ℝ) = (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (1 - γ / 2) := by
        rw [← Real.rpow_add hnpos, show γ / 2 + (1 - γ / 2) = (1 : ℝ) by ring, Real.rpow_one]
      have hq2 : (n : ℝ) ^ (γ / 2) ≤ 6 * I.card := by
        have hp : (0 : ℝ) < (n : ℝ) ^ (1 - γ / 2) := by positivity
        rw [hsplit] at hmain
        nlinarith
      have hsq : (n : ℝ) ^ (γ / 2) = (n : ℝ) ^ (γ / 4) * (n : ℝ) ^ (γ / 4) := by
        rw [← Real.rpow_add hnpos]; ring_nf
      have hp4 : (0 : ℝ) ≤ (n : ℝ) ^ (γ / 4) := by positivity
      nlinarith
    · intro u hu v hv
      have h0 : ∀ x ∈ I, dg G I x = 0 := by
        intro x hx
        unfold dg
        rw [card_eq_zero, filter_eq_empty_iff]
        intro y hy
        exact hind x hx y hy
      rw [h0 u hu, h0 v hv]
      simp

set_option maxHeartbeats 1000000 in
theorem dense_case (q : ℕ) (hq : 1 ≤ q) (η γ : ℝ) (hη : η = 1 / (4 * ((q : ℝ) + 1)))
    (hγ : γ = η ^ 3 / 100) (n : ℕ) (hn6 : 6 ≤ (n : ℝ) ^ (γ / 4))
    (hng : 1 / γ ≤ (n : ℝ) ^ ((1 : ℝ) / 2)) (hn2 : 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4))
    (G : SimpleGraph (Fin n)) (hq1 : (1 : ℝ) ≤ q) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hγ0 : 0 < γ)
    (hγη : γ ≤ η ^ 2 / 800) (hγ1 : γ ≤ 1 / 2) (hn0 : 0 < n) (hnpos : (0 : ℝ) < n)
    (hn1 : (1 : ℝ) ≤ n)
    (hsp : (n : ℝ) ^ (2 - γ / 2) < E2 G univ) :
    ∃ U : Finset (Fin n), (n : ℝ) ^ (γ / 4) ≤ U.card ∧
      ∀ u ∈ U, ∀ v ∈ U, q * dg G U u ≤ (q + 1) * dg G U v := by
    obtain ⟨Ws, -, hWsmax⟩ := exists_max_image ((univ : Finset (Fin n)).powerset)
      (fun W => (E2 G W : ℝ) / (W.card : ℝ) ^ (2 - γ)) ⟨univ, mem_powerset_self _⟩
    have hmaxR : ∀ R : Finset (Fin n), 0 < R.card → (E2 G R : ℝ) / (R.card : ℝ) ^ (2 - γ) ≤
        (E2 G Ws : ℝ) / (Ws.card : ℝ) ^ (2 - γ) :=
      fun R _ => hWsmax R (mem_powerset.mpr (subset_univ _))
    have huniv := hWsmax univ (mem_powerset_self _)
    rw [card_univ, Fintype.card_fin] at huniv
    have hΦu : (n : ℝ) ^ (γ / 2) < (E2 G univ : ℝ) / (n : ℝ) ^ (2 - γ) := by
      rw [lt_div_iff₀ (by positivity), ← Real.rpow_add hnpos]
      have e : γ / 2 + (2 - γ) = 2 - γ / 2 := by ring
      rw [e]; exact hsp
    have hΦs : (n : ℝ) ^ (γ / 2) < (E2 G Ws : ℝ) / (Ws.card : ℝ) ^ (2 - γ) :=
      lt_of_lt_of_le hΦu huniv
    have hnγ : (0 : ℝ) ≤ (n : ℝ) ^ (γ / 2) := by positivity
    have hw0 : 0 < Ws.card := by
      rcases Nat.eq_zero_or_pos Ws.card with h | h
      · have : Ws = ∅ := card_eq_zero.mp h
        subst this
        simp [E2] at hΦs
        linarith
      · exact h
    have hw : (0 : ℝ) < Ws.card := by exact_mod_cast hw0
    have hEs : (0 : ℝ) < E2 G Ws := by
      rcases Nat.eq_zero_or_pos (E2 G Ws) with h | h
      · rw [h, Nat.cast_zero, zero_div] at hΦs
        linarith
      · exact_mod_cast h
    have hΦw : (E2 G Ws : ℝ) / (Ws.card : ℝ) ^ (2 - γ) ≤ (Ws.card : ℝ) ^ γ := by
      rw [div_le_iff₀ (by positivity), ← Real.rpow_add hw, show γ + (2 - γ) = ((2 : ℕ) : ℝ) by
        norm_num, Real.rpow_natCast]
      have := E2_le G Ws
      have h' : (E2 G Ws : ℝ) ≤ (Ws.card : ℝ) * Ws.card := by exact_mod_cast this
      nlinarith
    have hwn : (n : ℝ) ^ ((1 : ℝ) / 2) < Ws.card := by
      have h1 : (n : ℝ) ^ (γ / 2) = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ γ := by
        rw [← Real.rpow_mul hnpos.le]; ring_nf
      have h2 : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ γ < (Ws.card : ℝ) ^ γ := by
        rw [← h1]; linarith
      exact (Real.rpow_lt_rpow_iff (by positivity) hw.le hγ0).mp h2
    have hwg : 1 ≤ γ * Ws.card := by
      have : 1 / γ < Ws.card := lt_of_le_of_lt hng hwn
      rw [div_lt_iff₀ hγ0] at this
      linarith
    -- minimum degree from removing one vertex
    have hP1 : ∀ v ∈ Ws, (E2 G Ws : ℝ) * (2 * Ws.card - γ * Ws.card - 1) ≤
        2 * dg G Ws v * (Ws.card : ℝ) ^ 2 := by
      intro v hv
      have hb := bound_poly G γ hγ0.le (by linarith only [hγ1]) Ws (Ws.erase v) hw0
        (fun h => hmaxR _ h)
      have hc : ((Ws.erase v).card : ℝ) = Ws.card - 1 := by
        rw [card_erase_of_mem hv, Nat.cast_sub (by omega)]; simp
      have he : (E2 G (Ws.erase v) : ℝ) + 2 * dg G Ws v = E2 G Ws := by
        exact_mod_cast E2_erase G hv
      rw [hc] at hb
      exact alg_P1 _ _ _ _ γ hEs.le hγ0.le hb he
    -- the set of high-degree vertices
    obtain ⟨U, hU⟩ : ∃ U : Finset (Fin n),
        U = Ws.filter (fun v => (1 + η) * (E2 G Ws : ℝ) ≤ (Ws.card : ℝ) * dg G Ws v) :=
      ⟨_, rfl⟩
    have hUW : U ⊆ Ws := by rw [hU]; exact filter_subset _ _
    have hW1c : ((Ws \ U).card : ℝ) = Ws.card - U.card := by
      rw [card_sdiff_of_subset hUW, Nat.cast_sub (card_le_card hUW)]
    have hsplit : (∑ v ∈ Ws \ U, (dg G Ws v : ℝ)) + ∑ v ∈ U, (dg G Ws v : ℝ) = E2 G Ws := by
      rw [sum_sdiff hUW]; unfold E2; push_cast; rfl
    have hsumU : (U.card : ℝ) * ((1 + η) * E2 G Ws) ≤
        (Ws.card : ℝ) * ∑ v ∈ U, (dg G Ws v : ℝ) := by
      calc (U.card : ℝ) * ((1 + η) * E2 G Ws) = ∑ _v ∈ U, (1 + η) * (E2 G Ws : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ U, (Ws.card : ℝ) * dg G Ws v := by
            apply sum_le_sum
            intro v hv
            rw [hU] at hv
            exact (mem_filter.mp hv).2
        _ = (Ws.card : ℝ) * ∑ v ∈ U, (dg G Ws v : ℝ) := by rw [mul_sum]
    have hsumW1 : ((Ws.card : ℝ) - U.card) * ((E2 G Ws : ℝ) * (2 * Ws.card - γ * Ws.card - 1)) ≤
        2 * (Ws.card : ℝ) ^ 2 * ∑ v ∈ Ws \ U, (dg G Ws v : ℝ) := by
      calc ((Ws.card : ℝ) - U.card) * ((E2 G Ws : ℝ) * (2 * Ws.card - γ * Ws.card - 1))
          = ∑ _v ∈ Ws \ U, (E2 G Ws : ℝ) * (2 * Ws.card - γ * Ws.card - 1) := by
            rw [sum_const, nsmul_eq_mul, hW1c]
        _ ≤ ∑ v ∈ Ws \ U, 2 * (Ws.card : ℝ) ^ 2 * dg G Ws v := by
            apply sum_le_sum
            intro v hv
            have := hP1 v (mem_sdiff.mp hv).1
            linarith
        _ = 2 * (Ws.card : ℝ) ^ 2 * ∑ v ∈ Ws \ U, (dg G Ws v : ℝ) := by rw [mul_sum]
    have hu0 : (0 : ℝ) ≤ U.card := by positivity
    have huw : (U.card : ℝ) ≤ Ws.card := by exact_mod_cast card_le_card hUW
    -- few high-degree vertices
    have hu : 2 * (U.card : ℝ) * η ≤ γ * Ws.card + 1 :=
      alg_hu _ _ _ η γ _ _ hEs hw hu0 hγ0.le hsumU hsumW1 hsplit
    have hSU := alg_SU _ _ _ γ _ _ hEs hw hu0 hγ0.le hsumW1 hsplit
    have hE1 : (E2 G Ws : ℝ) * (Ws.card ^ 2 - γ * Ws.card ^ 2 - Ws.card - 2 * Ws.card * U.card) ≤
        (Ws.card : ℝ) ^ 2 * E2 G (Ws \ U) := by
      have h := E2_sdiff G Ws U
      have h' : (E2 G Ws : ℝ) ≤ E2 G (Ws \ U) + 2 * ∑ v ∈ U, (dg G Ws v : ℝ) := by
        exact_mod_cast h
      exact alg_E1 _ _ _ γ _ _ hw hSU h'
    -- peeling the low-degree vertices
    obtain ⟨R, hRW1, hpe1, hpe2, hpe3⟩ :=
      peel G ((1 - η) * E2 G Ws / Ws.card) ⌈η * Ws.card / 2⌉₊ (Ws \ U)
    have hRWs : R ⊆ Ws := hRW1.trans sdiff_subset
    have hT1 : η * Ws.card / 2 ≤ (⌈η * Ws.card / 2⌉₊ : ℝ) := Nat.le_ceil _
    have hT2 : (⌈η * Ws.card / 2⌉₊ : ℝ) < η * Ws.card / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hRc : (R.card : ℝ) = Ws.card - U.card - ((Ws \ U) \ R).card := by
      have := card_sdiff_of_subset hRW1
      have h2 : R.card ≤ (Ws \ U).card := card_le_card hRW1
      have h3 : ((Ws \ U) \ R).card + R.card = (Ws \ U).card := by omega
      have h3' : (((Ws \ U) \ R).card : ℝ) + R.card = (Ws \ U).card := by exact_mod_cast h3
      linarith
    have hpe1' : (E2 G (Ws \ U) : ℝ) ≤ E2 G R +
        2 * ((1 - η) * E2 G Ws / Ws.card) * (((Ws \ U) \ R).card : ℝ) := hpe1
    rcases hpe3 with hA | hB
    · exfalso
      rw [hA] at hRc hpe1'
      have hb := bound_poly G γ hγ0.le (by linarith only [hγ1]) Ws R hw0 (fun h => hmaxR _ h)
      rw [hRc] at hb
      have hcomb := alg_comb _ _ _ _ η γ _ _ hEs hw hE1 hpe1' hb
      have hfin := alg_norm _ _ _ η γ hw hwg hcomb
      have ha0 : (0 : ℝ) ≤ (U.card : ℝ) / Ws.card := by positivity
      have hu1 : (U.card : ℝ) * η ≤ γ * Ws.card := by linarith only [hu, hwg]
      have ha1 : (U.card : ℝ) / Ws.card ≤ η ^ 2 / 100 := by
        rw [div_le_iff₀ hw]
        have h3 : (U.card : ℝ) * η ≤ η ^ 2 / 100 * Ws.card * η := by
          have e : γ * (Ws.card : ℝ) = η ^ 2 / 100 * Ws.card * η := by rw [hγ]; ring
          linarith only [hu1, e]
        exact le_of_mul_le_mul_right h3 hη0
      have ht1 : η / 2 ≤ (⌈η * Ws.card / 2⌉₊ : ℝ) / Ws.card := by
        rw [le_div_iff₀ hw]; linarith only [hT1]
      have ht2 : (⌈η * Ws.card / 2⌉₊ : ℝ) / Ws.card ≤ η / 2 + γ := by
        rw [div_le_iff₀ hw]; linarith only [hT2, hwg]
      exact caseA_contra η γ _ _ hη0 hη8 hγ ha0 ha1 ht1 ht2 hfin
    · -- the peeled set is nearly regular
      refine ⟨R, ?_, ?_⟩
      · have hT3 : (((Ws \ U) \ R).card : ℝ) ≤ η * Ws.card / 2 + 1 := by
          have : (((Ws \ U) \ R).card : ℝ) ≤ (⌈η * Ws.card / 2⌉₊ : ℝ) := by exact_mod_cast hpe2
          linarith
        have hu1 : (U.card : ℝ) * η ≤ γ * Ws.card := by linarith only [hu, hwg]
        have hu2 : (U.card : ℝ) ≤ η ^ 2 / 100 * Ws.card := by
          have h3 : (U.card : ℝ) * η ≤ η ^ 2 / 100 * Ws.card * η := by
            have e : γ * (Ws.card : ℝ) = η ^ 2 / 100 * Ws.card * η := by rw [hγ]; ring
            linarith only [hu1, e]
          exact le_of_mul_le_mul_right h3 hη0
        have hhalf := alg_size _ _ _ _ η γ hw hη0 hη8 hγη hu2 hT3 hwg hRc
        have hq4 : (n : ℝ) ^ ((1 : ℝ) / 2) =
            (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hnpos]; norm_num
        have hγ4 : (n : ℝ) ^ (γ / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have hp4 : (0 : ℝ) ≤ (n : ℝ) ^ (γ / 4) := by positivity
        rw [hq4] at hwn
        nlinarith
      · intro x hx y hy
        have hxW1 := hRW1 hx
        have hx1 : ¬ ((1 + η) * (E2 G Ws : ℝ) ≤ (Ws.card : ℝ) * dg G Ws x) := by
          intro h
          exact (mem_sdiff.mp hxW1).2
            (by rw [hU]; exact mem_filter.mpr ⟨(mem_sdiff.mp hxW1).1, h⟩)
        push_neg at hx1
        have hdx : (dg G R x : ℝ) ≤ dg G Ws x := by exact_mod_cast dg_mono G hRWs x
        have hdy : (1 - η) * E2 G Ws / Ws.card ≤ (dg G R y : ℝ) := hB y hy
        rw [div_le_iff₀ hw] at hdy
        have hqη : (q : ℝ) * (1 + η) ≤ ((q : ℝ) + 1) * (1 - η) := by
          have : η * (2 * q + 1) ≤ 1 := by
            rw [hη, div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
          nlinarith
        have := alg_deg q _ _ _ _ _ η hq1 hw hdx hx1 hdy hqη hEs
        have h' : ((q * dg G R x : ℕ) : ℝ) < (((q + 1) * dg G R y : ℕ) : ℝ) := by
          push_cast; linarith
        exact le_of_lt (by exact_mod_cast h')


theorem main_n (q : ℕ) (hq : 1 ≤ q) (η γ : ℝ) (hη : η = 1 / (4 * ((q : ℝ) + 1)))
    (hγ : γ = η ^ 3 / 100) (n : ℕ) (hn6 : 6 ≤ (n : ℝ) ^ (γ / 4))
    (hng : 1 / γ ≤ (n : ℝ) ^ ((1 : ℝ) / 2)) (hn2 : 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4))
    (G : SimpleGraph (Fin n)) :
    ∃ U : Finset (Fin n), (n : ℝ) ^ (γ / 4) ≤ U.card ∧
      ∀ u ∈ U, ∀ v ∈ U, q * dg G U u ≤ (q + 1) * dg G U v := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη8 : η ≤ 1 / 8 := by
    rw [hη, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγη : γ ≤ η ^ 2 / 800 := by rw [hγ]; nlinarith [sq_nonneg η]
  have hγ1 : γ ≤ 1 / 2 := by nlinarith
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num)] at hn2
      linarith
    · exact h
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  by_cases hsp : (E2 G univ : ℝ) ≤ (n : ℝ) ^ (2 - γ / 2)
  · exact sparse_case q hq η γ hη hγ n hn6 hng hn2 G hq1 hη0 hη8 hγ0 hγη hγ1 hn0 hnpos hn1 hsp
  · push_neg at hsp
    exact dense_case q hq η γ hη hγ n hn6 hng hn2 G hq1 hη0 hη8 hγ0 hγη hγ1 hn0 hnpos hn1 hsp

end OMA.P_E82R3H1

theorem OMA.solution : OMA.R_Erdos82_erdos_82_R3.H1 := by
  intro q hq
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (4 * ((q : ℝ) + 1)) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = η ^ 3 / 100 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  refine ⟨γ / 4, by positivity, ⌈(6 : ℝ) ^ (4 / γ) + (1 / γ) ^ 2 + 16⌉₊, ?_⟩
  intro n hn G
  have hnr : (6 : ℝ) ^ (4 / γ) + (1 / γ) ^ 2 + 16 ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h6pos : (0 : ℝ) ≤ (6 : ℝ) ^ (4 / γ) := by positivity
  have hsq0 : (0 : ℝ) ≤ (1 / γ) ^ 2 := by positivity
  have hn6 : 6 ≤ (n : ℝ) ^ (γ / 4) := by
    calc (6 : ℝ) = ((6 : ℝ) ^ (4 / γ)) ^ (γ / 4) := by
          rw [← Real.rpow_mul (by norm_num), show 4 / γ * (γ / 4) = (1 : ℝ) by field_simp,
            Real.rpow_one]
      _ ≤ (n : ℝ) ^ (γ / 4) := Real.rpow_le_rpow h6pos (by linarith) (by positivity)
  have hng : 1 / γ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    calc 1 / γ = Real.sqrt ((1 / γ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hn2 : 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ 4) ^ (((4 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ = (16 : ℝ) ^ ((1 : ℝ) / 4) := by norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  exact OMA.P_E82R3H1.main_n q hq η γ hη hγ n hn6 hng hn2 G
