import OMAStatements.S_mo_488172
import Mathlib

open OMA.S_mo_488172.CelticTransfer in
theorem mg488_pair_len {α : Type} [DecidableEq α] : ∀ (k : ℕ) (l : List α), l.length + 1 ≤ k →
    (pairingsAux k l).length = matchingCount l.length := by
  intro k
  induction k with
  | zero => intro l h; omega
  | succ k ih =>
    intro l h
    match l with
    | [] => simp [pairingsAux, matchingCount]
    | [a] => simp [pairingsAux, matchingCount]
    | a :: b :: ys =>
      simp only [pairingsAux, List.length_flatMap, List.length_map]
      have : ∀ x ∈ b :: ys, (pairingsAux k ((b :: ys).erase x)).length =
          matchingCount ys.length := by
        intro x hx
        rw [ih _ (by rw [List.length_erase_of_mem hx]; simp only [List.length_cons] at h ⊢; omega),
          List.length_erase_of_mem hx]
        simp
      rw [List.map_congr_left this, List.map_const', List.sum_replicate, smul_eq_mul]
      simp [matchingCount]

open OMA.S_mo_488172.CelticTransfer in
theorem mg488_conf_len {α : Type} [DecidableEq α] (ts : List (List α)) :
    (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod := by
  induction ts with
  | nil => simp [configurations]
  | cons t ts ih =>
    simp only [configurations, List.length_flatMap, List.length_map, ih, List.map_cons,
      List.prod_cons]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, pairings,
      mg488_pair_len _ _ (le_refl _)]

open Polynomial OMA.S_mo_488172.CelticTransfer in
theorem mg488_coeff {α : Type} [DecidableEq α] (b : Finset α) (γ : α → α)
    (ts : List (List α)) : ∀ (w : α → α) (g : ℕ), (transfer b γ ts w).coeff g =
      ((configurations ts).filter (fun ps => score b γ w ps = g)).length := by
  induction ts with
  | nil =>
    intro w g
    simp only [transfer, configurations, score, coeff_X_pow]
    by_cases h : g = boundaryCount b γ w
    · subst h; simp [score]
    · rw [if_neg h]; simp [score, Ne.symm h]
  | cons t ts ih =>
    intro w g
    simp only [transfer, configurations, score]
    rw [← lcoeff_apply, map_list_sum, List.map_map, List.filter_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, lcoeff_apply, coeff_X_pow_mul', List.filter_map,
      List.length_map]
    split_ifs with hle
    · rw [ih]
      congr 1
      apply List.filter_congr
      intro ps _
      have hsc : score b γ w (p :: ps) = (install w p).1 + score b γ (install w p).2 ps := rfl
      simp only [Function.comp_apply]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hsc]
      constructor <;> intro hh <;> omega
    · symm
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro ps _
      have hsc : score b γ w (p :: ps) = (install w p).1 + score b γ (install w p).2 ps := rfl
      simp only [Function.comp_apply, decide_eq_true_eq]
      rw [hsc]
      omega

open Polynomial OMA.S_mo_488172.CelticTransfer in
theorem mg488_eval {α : Type} [DecidableEq α] (b : Finset α) (γ : α → α)
    (ts : List (List α)) : ∀ w, (transfer b γ ts w).eval 1 = (configurations ts).length := by
  induction ts with
  | nil => intro w; simp [transfer, configurations]
  | cons t ts ih =>
    intro w
    simp only [transfer, configurations, List.length_flatMap, List.length_map]
    rw [← Polynomial.coe_evalRingHom, map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [ih]

open OMA.S_mo_488172 in
theorem mg488_tiles (n : ℕ) :
    ((CelticSquare.tiles n).map (fun t => CelticTransfer.matchingCount t.length)).prod =
      3 ^ (n * n) := by
  have h1 : ∀ t ∈ CelticSquare.tiles n, CelticTransfer.matchingCount t.length = 3 := by
    intro t ht
    simp [CelticSquare.tiles] at ht
    obtain ⟨r, c, rfl⟩ := ht
    simp [CelticSquare.tile, CelticTransfer.matchingCount]
  rw [List.map_congr_left h1, List.map_const', List.prod_replicate]
  congr 1
  simp [CelticSquare.tiles, Function.comp_def, List.sum_ofFn]

open scoped Classical in
open OMA.S_mo_488172.CelticTransfer OMA.S_mo_488172.CelticColors in
theorem mg488_resp {V E Q : Type} {P : V → Type} (edge : (v : V) → P v → E) (χ : E → Q)
    (s : Routing P) (hloc : ∀ v, localOK edge χ v (s v)) (a b : E)
    (hab : Relation.EqvGen (adjacent edge s) a b) : χ a = χ b := by
  induction hab with
  | rel x y hxy =>
    obtain ⟨v, i, rfl, rfl⟩ := hxy
    exact hloc v i
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

open scoped Classical in
open OMA.S_mo_488172.CelticTransfer OMA.S_mo_488172.CelticColors in
theorem mg488_lift {V E B Q : Type} {P : V → Type} [Fintype V] [∀ v, Fintype (P v)]
    [Fintype E] [Fintype Q] (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q)
    (s : Routing P) :
    Fintype.card {χ : FixedColor bd c // ∀ v, localOK edge χ.val v (s v)} =
    Fintype.card {h : Component edge s → Q // ∀ b, h (component edge s (bd b)) = c b} := by
  apply Fintype.card_congr
  exact
  { toFun := fun χ => ⟨Quotient.lift χ.1.1
        (fun a b hab => mg488_resp edge χ.1.1 s χ.2 a b hab), fun b => χ.1.2 b⟩
    invFun := fun h => ⟨⟨fun e => h.1 (component edge s e), fun b => h.2 b⟩, fun v i => by
        show h.1 (component edge s (edge v i)) = h.1 (component edge s (edge v ((s v).val i)))
        exact congrArg h.val (Quotient.sound (s := Relation.EqvGen.setoid (adjacent edge s))
          (Relation.EqvGen.rel _ _
          (show adjacent edge s (edge v i) (edge v ((s v).val i)) from ⟨v, i, rfl, rfl⟩)))⟩
    left_inv := fun χ => rfl
    right_inv := fun h => by
      apply Subtype.ext; funext z
      induction z using Quotient.ind
      rfl }

open scoped Classical in
open OMA.S_mo_488172.CelticTransfer OMA.S_mo_488172.CelticColors in
theorem mg488_count {V E B Q : Type} {P : V → Type} [Fintype V] [∀ v, Fintype (P v)]
    [Fintype E] [Fintype Q] (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q)
    (s : Routing P) :
    Fintype.card {h : Component edge s → Q // ∀ b, h (component edge s (bd b)) = c b} =
      if agrees (component edge s ∘ bd) c then (Nat.card Q)^closedCount edge bd s else 0 := by
  split_ifs with hag
  · let R := Set.range (component edge s ∘ bd)
    have e : {h : Component edge s → Q // ∀ b, h (component edge s (bd b)) = c b} ≃
        ({z // z ∉ R} → Q) :=
      { toFun := fun h z => h.val z.val
        invFun := fun g => ⟨fun z => if hz : z ∈ R then c hz.choose else g ⟨z, hz⟩, fun b => by
          have hz : component edge s (bd b) ∈ R := ⟨b, rfl⟩
          dsimp only
          rw [dif_pos hz]
          exact hag _ _ hz.choose_spec⟩
        left_inv := fun h => by
          apply Subtype.ext; funext z
          by_cases hz : z ∈ R
          · simp only [dif_pos hz]
            rw [← h.2 hz.choose]; exact congrArg h.val hz.choose_spec
          · simp only [dif_neg hz]
        right_inv := fun g => by
          funext z; simp only [dif_neg z.2] }
    rw [Fintype.card_congr e, Fintype.card_fun]
    simp only [closedCount, Nat.card_eq_fintype_card]
    rfl
  · rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨h, hh⟩
    apply hag
    intro i j hij
    rw [← hh i, ← hh j]
    exact congrArg h hij

open scoped Classical in
open OMA.S_mo_488172.CelticTransfer OMA.S_mo_488172.CelticColors in
theorem mg488_p4 : ∀ {V E B Q : Type} {P : V → Type} [Fintype V] [∀ v, Fintype (P v)] [Fintype E]
      [Fintype Q] (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q),
      (∑ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v)) =
      ∑ s : Routing P, if agrees (component edge s ∘ bd) c then
        (Nat.card Q)^closedCount edge bd s else 0 := by
  intro V E B Q P _ _ _ _ edge bd c
  have hA : ∀ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v) =
      ∑ s : Routing P, if (∀ v, localOK edge χ.val v (s v)) then 1 else 0 := by
    intro χ
    rw [Finset.sum_boole, ← Fintype.card_subtype]
    simp only [Nat.card_eq_fintype_card, Nat.cast_id]
    rw [← Fintype.card_pi]
    exact Fintype.card_congr (Equiv.subtypePiEquivPi).symm
  rw [Finset.sum_congr rfl (fun χ _ => hA χ), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← mg488_count edge bd c s, ← mg488_lift edge bd c s, Fintype.card_subtype,
    Finset.sum_boole]
  simp

open scoped Classical in
open OMA.S_mo_488172 OMA.S_mo_488172.CelticTransfer OMA.S_mo_488172.CelticColors in
theorem OMA.solution : type_of% @OMA.S_mo_488172.main := by
  refine ⟨?_, ?_, ?_, mg488_p4⟩
  · intro n g
    rw [CelticSquare.distribution, mg488_coeff, mg488_conf_len, mg488_tiles]
    push_cast
    rfl
  · intro n
    rw [CelticSquare.distribution, mg488_eval, mg488_conf_len, mg488_tiles]
  · intro α _ b γ w ts g
    exact ⟨mg488_coeff b γ ts w g, mg488_conf_len ts⟩
