import OMAStatements.S_mo_425757
import Mathlib.Tactic

open OMA.S_mo_425757

namespace OMA.P_mo_425757

section GroupW2

lemma mulW2_assoc (u v w : W2) : mulW2 (mulW2 u v) w = mulW2 u (mulW2 v w) := by
  rcases u with ⟨_ | _, a, b⟩ <;> rcases v with ⟨_ | _, c, d⟩ <;> rcases w with ⟨_ | _, e, f⟩ <;>
    simp [mulW2] <;> omega

lemma mulW2_one_left (u : W2) : mulW2 (piW2 0 0) u = u := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp [mulW2, piW2]

lemma mulW2_one_right (u : W2) : mulW2 u (piW2 0 0) = u := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp [mulW2, piW2]

lemma mulW2_inv_left (u : W2) : mulW2 (invW2 u) u = piW2 0 0 := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp [mulW2, invW2, piW2]

lemma mulW2_inv_right (u : W2) : mulW2 u (invW2 u) = piW2 0 0 := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp [mulW2, invW2, piW2]

lemma invW2_invW2 (u : W2) : invW2 (invW2 u) = u := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp [invW2]

lemma invW2_mul (u v : W2) : invW2 (mulW2 u v) = mulW2 (invW2 v) (invW2 u) := by
  rcases u with ⟨_ | _, a, b⟩ <;> rcases v with ⟨_ | _, c, d⟩ <;>
    simp [mulW2, invW2] <;> omega

lemma s1W2_sq : mulW2 s1W2 s1W2 = piW2 0 0 := rfl
lemma s0W2_sq : mulW2 s0W2 s0W2 = piW2 0 0 := rfl
lemma omW2_omInvW2 : mulW2 omW2 omInvW2 = piW2 0 0 := rfl
lemma omInvW2_omW2 : mulW2 omInvW2 omW2 = piW2 0 0 := rfl

lemma mulW2_s1_left_cancel (u v : W2) : mulW2 s1W2 u = v ↔ u = mulW2 s1W2 v := by
  constructor <;> rintro rfl <;> simp [← mulW2_assoc, s1W2_sq, mulW2_one_left]

lemma mulW2_s0_left_cancel (u v : W2) : mulW2 s0W2 u = v ↔ u = mulW2 s0W2 v := by
  constructor <;> rintro rfl <;> simp [← mulW2_assoc, s0W2_sq, mulW2_one_left]

lemma mulW2_inv_left_cancel (w u v : W2) : mulW2 w u = v ↔ u = mulW2 (invW2 w) v := by
  constructor <;> rintro rfl
  · simp [← mulW2_assoc, mulW2_inv_left, mulW2_one_left]
  · simp [← mulW2_assoc, mulW2_inv_right, mulW2_one_left]

lemma mulW2_s1_right_cancel (u v : W2) : mulW2 u s1W2 = v ↔ u = mulW2 v s1W2 := by
  constructor <;> rintro rfl <;> simp [mulW2_assoc, s1W2_sq, mulW2_one_right]

lemma mulW2_s0_right_cancel (u v : W2) : mulW2 u s0W2 = v ↔ u = mulW2 v s0W2 := by
  constructor <;> rintro rfl <;> simp [mulW2_assoc, s0W2_sq, mulW2_one_right]

lemma detValW2_mul (u v : W2) : detValW2 (mulW2 u v) = detValW2 u + detValW2 v := by
  rcases u with ⟨_ | _, a, b⟩ <;> rcases v with ⟨_ | _, c, d⟩ <;>
    simp [detValW2, mulW2] <;> omega

lemma detValW2_inv (u : W2) : detValW2 (invW2 u) = -detValW2 u := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp [detValW2, invW2] <;> omega

lemma lenW2_inv (u : W2) : lenW2 (invW2 u) = lenW2 u := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp [lenW2, invW2] <;> omega

lemma lenW2_subadd (u v : W2) : lenW2 (mulW2 u v) ≤ lenW2 u + lenW2 v := by
  rcases u with ⟨_ | _, a, b⟩ <;> rcases v with ⟨_ | _, c, d⟩ <;>
    simp [lenW2, mulW2] <;> omega

lemma lenW2_s1_mul (u : W2) :
    lenW2 (mulW2 s1W2 u) = lenW2 u + 1 ∨ lenW2 (mulW2 s1W2 u) + 1 = lenW2 u := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp [lenW2, mulW2, s1W2] <;> omega

lemma lenW2_s0_mul (u : W2) :
    lenW2 (mulW2 s0W2 u) = lenW2 u + 1 ∨ lenW2 (mulW2 s0W2 u) + 1 = lenW2 u := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp [lenW2, mulW2, s0W2] <;> omega

lemma lenW2_mul_s1 (u : W2) :
    lenW2 (mulW2 u s1W2) = lenW2 u + 1 ∨ lenW2 (mulW2 u s1W2) + 1 = lenW2 u := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp [lenW2, mulW2, s1W2] <;> omega

lemma lenW2_mul_s0 (u : W2) :
    lenW2 (mulW2 u s0W2) = lenW2 u + 1 ∨ lenW2 (mulW2 u s0W2) + 1 = lenW2 u := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp [lenW2, mulW2, s0W2] <;> omega

lemma lenW2_pos_descent (w : W2) (hw : 0 < lenW2 w) :
    lenW2 (mulW2 s1W2 w) < lenW2 w ∨ lenW2 (mulW2 s0W2 w) < lenW2 w := by
  rcases w with ⟨_ | _, a, b⟩ <;> simp [lenW2, mulW2, s1W2, s0W2] at * <;> omega

lemma lenW2_zero_mul_left {w : W2} (hw : lenW2 w = 0) (u : W2) :
    lenW2 (mulW2 w u) = lenW2 u := by
  rcases w with ⟨_ | _, a, b⟩ <;> rcases u with ⟨_ | _, c, d⟩ <;>
    simp [lenW2, mulW2] at * <;> omega

lemma lenW2_zero_conj {w : W2} (hw : lenW2 w = 0) :
    (w.1 = false ∧ mulW2 w s1W2 = mulW2 s1W2 w ∧ mulW2 w s0W2 = mulW2 s0W2 w) ∨
    (w.1 = true ∧ mulW2 w s1W2 = mulW2 s0W2 w ∧ mulW2 w s0W2 = mulW2 s1W2 w) := by
  rcases w with ⟨_ | _, a, b⟩ <;> simp [lenW2, mulW2, s1W2, s0W2] at * <;> omega

end GroupW2

section HeckeEvalBasic

variable {R : Type} [CommRing R]

@[simp] lemma heckeEval_nil (u : W2) : heckeEval ([] : List (W2 × R)) u = 0 := by
  simp [heckeEval]

@[simp] lemma heckeEval_cons (wc : W2 × R) (h : List (W2 × R)) (u : W2) :
    heckeEval (wc :: h) u = (if u = wc.1 then wc.2 else 0) + heckeEval h u := by
  simp [heckeEval]

@[simp] lemma heckeEval_append (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (h1 ++ h2) u = heckeEval h1 u + heckeEval h2 u := by
  simp [heckeEval]

lemma heckeEval_flatMap {α : Type} (l : List α) (f : α → List (W2 × R)) (u : W2) :
    heckeEval (l.flatMap f) u = (l.map (fun x => heckeEval (f x) u)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

lemma heckeEval_scale (c : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (h.map (fun wc => (wc.1, c * wc.2))) u = c * heckeEval h u := by
  induction h with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, heckeEval_cons, ih]
    split_ifs <;> ring

lemma heckeEval_scale_right (c : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (h.map (fun wc => (wc.1, wc.2 * c))) u = heckeEval h u * c := by
  induction h with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, heckeEval_cons, ih]
    split_ifs <;> ring

lemma heckeEval_map_mul_left (w : W2) (h : List (W2 × R)) (u : W2) :
    heckeEval (h.map (fun wc => (mulW2 w wc.1, wc.2))) u = heckeEval h (mulW2 (invW2 w) u) := by
  induction h with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, heckeEval_cons, ih]
    have hiff : u = mulW2 w a.1 ↔ mulW2 (invW2 w) u = a.1 := by
      rw [eq_comm, mulW2_inv_left_cancel, eq_comm]
    by_cases h1 : u = mulW2 w a.1
    · have h2 := hiff.mp h1
      rw [if_pos h1, if_pos h2]
    · have h2 : mulW2 (invW2 w) u ≠ a.1 := fun h => h1 (hiff.mpr h)
      rw [if_neg h1, if_neg h2]

lemma sum_map_eq_sum_nodup (S : List W2) (hS : S.Nodup) (h : List (W2 × R))
    (hmem : ∀ wc ∈ h, wc.1 ∈ S) (f : W2 → R) :
    (h.map (fun wc => wc.2 * f wc.1)).sum = (S.map (fun w => heckeEval h w * f w)).sum := by
  induction h with
  | nil =>
    simp only [List.map_nil, List.sum_nil, heckeEval_nil, zero_mul]
    induction S with
    | nil => rfl
    | cons x xs ih => simp [ih]
  | cons wc t ih =>
    have hmem_t : ∀ p ∈ t, p.1 ∈ S := fun p hp => hmem p (List.mem_cons_of_mem wc hp)
    have hmem_w : wc.1 ∈ S := hmem wc List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, ih hmem_t]
    have hsplit : (S.map (fun w => heckeEval (wc :: t) w * f w)).sum =
        (S.map (fun w => if w = wc.1 then wc.2 * f wc.1 else 0)).sum +
        (S.map (fun w => heckeEval t w * f w)).sum := by
      clear ih hmem hmem_t hmem_w hS
      induction S with
      | nil => simp
      | cons x xs ihs =>
        simp only [List.map_cons, List.sum_cons]
        rw [heckeEval_cons, ihs]
        by_cases hxw : x = wc.1
        · subst hxw; simp; ring
        · simp [hxw]; ring
    rw [hsplit]
    have hsingle : (S.map (fun w => if w = wc.1 then wc.2 * f wc.1 else 0)).sum = wc.2 * f wc.1 := by
      clear ih hmem hmem_t hsplit
      induction S with
      | nil => simp at hmem_w
      | cons x xs ihs =>
        simp only [List.nodup_cons] at hS
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem_w with hxw | hxs
        · rw [hxw]
          simp only [↓reduceIte]
          have hzero : (xs.map (fun w => if w = x then wc.2 * f x else 0)).sum = 0 := by
            have hxnotin : x ∉ xs := hS.1
            clear ihs hS hxw hmem_w
            induction xs with
            | nil => simp
            | cons y ys ihy =>
              simp only [List.mem_cons, not_or] at hxnotin
              simp only [List.map_cons, List.sum_cons]
              rw [if_neg (Ne.symm hxnotin.1), zero_add]
              exact ihy hxnotin.2
          rw [hzero, add_zero]
        · have hne : x ≠ wc.1 := fun h => hS.1 (h ▸ hxs)
          rw [if_neg hne, zero_add]
          exact ihs hS.2 hxs
    rw [hsingle]

lemma sum_map_eq_of_heckeEval_eq (h1 h2 : List (W2 × R))
    (heq : heckeEval h1 = heckeEval h2) (f : W2 → R) :
    (h1.map (fun wc => wc.2 * f wc.1)).sum = (h2.map (fun wc => wc.2 * f wc.1)).sum := by
  let S := ((h1.map Prod.fst) ++ (h2.map Prod.fst)).dedup
  have hS : S.Nodup := List.nodup_dedup _
  have hm1 : ∀ wc ∈ h1, wc.1 ∈ S := fun wc h =>
    List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map_of_mem h))
  have hm2 : ∀ wc ∈ h2, wc.1 ∈ S := fun wc h =>
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map_of_mem h))
  rw [sum_map_eq_sum_nodup S hS h1 hm1 f, sum_map_eq_sum_nodup S hS h2 hm2 f]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  rw [heq]

end HeckeEvalBasic

section HeckeAlgebra

variable {R : Type} [CommRing R]

lemma heckeEval_heckeMulS1 (q : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS1 q h) u =
      if lenW2 (mulW2 s1W2 u) < lenW2 u then
        heckeEval h u * (q - 1) + heckeEval h (mulW2 s1W2 u)
      else
        heckeEval h (mulW2 s1W2 u) * q := by
  induction h with
  | nil => simp [heckeMulS1]
  | cons wc t ih =>
    rcases wc with ⟨w, c⟩
    have hstep : heckeMulS1 q ((w, c) :: t) =
        (if lenW2 (mulW2 s1W2 w) < lenW2 w then
          [(w, c * (q - 1)), (mulW2 s1W2 w, c * q)]
        else [(mulW2 s1W2 w, c)]) ++ heckeMulS1 q t := rfl
    rw [hstep, heckeEval_append, ih]
    have hneq : mulW2 s1W2 w ≠ w := by
      intro heq
      have := lenW2_s1_mul w
      rw [heq] at this
      omega
    have huw : mulW2 s1W2 (mulW2 s1W2 w) = w := by
      rw [← mulW2_assoc, s1W2_sq, mulW2_one_left]
    by_cases hw : lenW2 (mulW2 s1W2 w) < lenW2 w
    · simp only [hw, ↓reduceIte, heckeEval_cons, heckeEval_nil, add_zero]
      by_cases hu1 : u = w
      · subst hu1; simp [hw, hneq, Ne.symm hneq]; ring
      · by_cases hu2 : u = mulW2 s1W2 w
        · subst hu2
          have hnot : ¬ lenW2 w < lenW2 (mulW2 s1W2 w) := by omega
          simp [hnot, huw, hneq]; ring
        · have hu1' : mulW2 s1W2 u ≠ w := by
            intro h; apply hu2; rw [← h, ← mulW2_assoc, s1W2_sq, mulW2_one_left]
          split_ifs <;> simp [hu1, hu2, hu1'] <;> ring
    · simp only [hw, ↓reduceIte, heckeEval_cons, heckeEval_nil, add_zero]
      by_cases hu2 : u = mulW2 s1W2 w
      · subst hu2
        have hlt : lenW2 w < lenW2 (mulW2 s1W2 w) := by
          have := lenW2_s1_mul w; omega
        simp [hlt, huw, hneq]; ring
      · have hu1' : mulW2 s1W2 u ≠ w := by
          intro h; apply hu2; rw [← h, ← mulW2_assoc, s1W2_sq, mulW2_one_left]
        by_cases hlt : lenW2 (mulW2 s1W2 u) < lenW2 u
        · have hu1 : u ≠ w := fun h => hw (h ▸ hlt)
          simp [hlt, hu1, hu2, hu1']
        · simp [hlt, hu2, hu1']

lemma heckeEval_heckeMulS0 (q : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS0 q h) u =
      if lenW2 (mulW2 s0W2 u) < lenW2 u then
        heckeEval h u * (q - 1) + heckeEval h (mulW2 s0W2 u)
      else
        heckeEval h (mulW2 s0W2 u) * q := by
  induction h with
  | nil => simp [heckeMulS0]
  | cons wc t ih =>
    rcases wc with ⟨w, c⟩
    have hstep : heckeMulS0 q ((w, c) :: t) =
        (if lenW2 (mulW2 s0W2 w) < lenW2 w then
          [(w, c * (q - 1)), (mulW2 s0W2 w, c * q)]
        else [(mulW2 s0W2 w, c)]) ++ heckeMulS0 q t := rfl
    rw [hstep, heckeEval_append, ih]
    have hneq : mulW2 s0W2 w ≠ w := by
      intro heq
      have := lenW2_s0_mul w
      rw [heq] at this
      omega
    have huw : mulW2 s0W2 (mulW2 s0W2 w) = w := by
      rw [← mulW2_assoc, s0W2_sq, mulW2_one_left]
    by_cases hw : lenW2 (mulW2 s0W2 w) < lenW2 w
    · simp only [hw, ↓reduceIte, heckeEval_cons, heckeEval_nil, add_zero]
      by_cases hu1 : u = w
      · subst hu1; simp [hw, hneq, Ne.symm hneq]; ring
      · by_cases hu2 : u = mulW2 s0W2 w
        · subst hu2
          have hnot : ¬ lenW2 w < lenW2 (mulW2 s0W2 w) := by omega
          simp [hnot, huw, hneq]; ring
        · have hu1' : mulW2 s0W2 u ≠ w := by
            intro h; apply hu2; rw [← h, ← mulW2_assoc, s0W2_sq, mulW2_one_left]
          split_ifs <;> simp [hu1, hu2, hu1'] <;> ring
    · simp only [hw, ↓reduceIte, heckeEval_cons, heckeEval_nil, add_zero]
      by_cases hu2 : u = mulW2 s0W2 w
      · subst hu2
        have hlt : lenW2 w < lenW2 (mulW2 s0W2 w) := by
          have := lenW2_s0_mul w; omega
        simp [hlt, huw, hneq]; ring
      · have hu1' : mulW2 s0W2 u ≠ w := by
          intro h; apply hu2; rw [← h, ← mulW2_assoc, s0W2_sq, mulW2_one_left]
        by_cases hlt : lenW2 (mulW2 s0W2 u) < lenW2 u
        · have hu1 : u ≠ w := fun h => hw (h ▸ hlt)
          simp [hlt, hu1, hu2, hu1']
        · simp [hlt, hu2, hu1']

lemma heckeMulS1_congr (q : R) {h1 h2 : List (W2 × R)} (heq : heckeEval h1 = heckeEval h2) :
    heckeEval (heckeMulS1 q h1) = heckeEval (heckeMulS1 q h2) := by
  ext u; simp [heckeEval_heckeMulS1, heq]

lemma heckeMulS0_congr (q : R) {h1 h2 : List (W2 × R)} (heq : heckeEval h1 = heckeEval h2) :
    heckeEval (heckeMulS0 q h1) = heckeEval (heckeMulS0 q h2) := by
  ext u; simp [heckeEval_heckeMulS0, heq]

lemma heckeMulS1_append (q : R) (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS1 q (h1 ++ h2)) u =
      heckeEval (heckeMulS1 q h1) u + heckeEval (heckeMulS1 q h2) u := by
  simp only [heckeEval_heckeMulS1, heckeEval_append]
  split_ifs <;> ring

lemma heckeMulS0_append (q : R) (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS0 q (h1 ++ h2)) u =
      heckeEval (heckeMulS0 q h1) u + heckeEval (heckeMulS0 q h2) u := by
  simp only [heckeEval_heckeMulS0, heckeEval_append]
  split_ifs <;> ring

lemma heckeMulS1_scale (q c : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS1 q (h.map (fun wc => (wc.1, c * wc.2)))) u =
      c * heckeEval (heckeMulS1 q h) u := by
  simp only [heckeEval_heckeMulS1, heckeEval_scale]
  split_ifs <;> ring

lemma heckeMulS0_scale (q c : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS0 q (h.map (fun wc => (wc.1, c * wc.2)))) u =
      c * heckeEval (heckeMulS0 q h) u := by
  simp only [heckeEval_heckeMulS0, heckeEval_scale]
  split_ifs <;> ring

lemma heckeMulS1_sq (q : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS1 q (heckeMulS1 q h)) u =
      (q - 1) * heckeEval (heckeMulS1 q h) u + q * heckeEval h u := by
  have huw : mulW2 s1W2 (mulW2 s1W2 u) = u := by
    rw [← mulW2_assoc, s1W2_sq, mulW2_one_left]
  have hlen := lenW2_s1_mul u
  simp only [heckeEval_heckeMulS1, huw]
  split_ifs with h1 h2 <;> try omega
  · ring
  · ring

lemma heckeMulS0_sq (q : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS0 q (heckeMulS0 q h)) u =
      (q - 1) * heckeEval (heckeMulS0 q h) u + q * heckeEval h u := by
  have huw : mulW2 s0W2 (mulW2 s0W2 u) = u := by
    rw [← mulW2_assoc, s0W2_sq, mulW2_one_left]
  have hlen := lenW2_s0_mul u
  simp only [heckeEval_heckeMulS0, huw]
  split_ifs with h1 h2 <;> try omega
  · ring
  · ring

lemma heckeMulBasis_congr (q : R) (w : W2) {h1 h2 : List (W2 × R)}
    (heq : heckeEval h1 = heckeEval h2) :
    heckeEval (heckeMulBasis q w h1) = heckeEval (heckeMulBasis q w h2) := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    unfold heckeMulBasis
    split_ifs with h0 h1lt h0lt
    · ext u; simp [heckeEval_map_mul_left, heq]
    · exact heckeMulS1_congr q (ih _ h1lt _ rfl)
    · exact heckeMulS0_congr q (ih _ h0lt _ rfl)
    · exact heq

lemma heckeMulBasis_append (q : R) (w : W2) (h1 h2 : List (W2 × R)) :
    ∀ u : W2, heckeEval (heckeMulBasis q w (h1 ++ h2)) u =
      heckeEval (heckeMulBasis q w h1) u + heckeEval (heckeMulBasis q w h2) u := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro u
    subst hn
    unfold heckeMulBasis
    split_ifs with h0 h1lt h0lt
    · simp
    · have ihu := ih _ h1lt _ rfl u
      have ihsu := ih _ h1lt _ rfl (mulW2 s1W2 u)
      simp only [heckeEval_heckeMulS1, ihu, ihsu]
      split_ifs <;> ring
    · have ihu := ih _ h0lt _ rfl u
      have ihsu := ih _ h0lt _ rfl (mulW2 s0W2 u)
      simp only [heckeEval_heckeMulS0, ihu, ihsu]
      split_ifs <;> ring
    · simp

lemma heckeMulBasis_scale (q c : R) (w : W2) (h : List (W2 × R)) :
    ∀ u : W2, heckeEval (heckeMulBasis q w (h.map (fun wc => (wc.1, c * wc.2)))) u =
      c * heckeEval (heckeMulBasis q w h) u := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro u
    subst hn
    unfold heckeMulBasis
    split_ifs with h0 h1lt h0lt
    · rw [heckeEval_map_mul_left, heckeEval_scale, heckeEval_map_mul_left]
    · have ihu : heckeEval (heckeMulBasis q (mulW2 s1W2 w) (h.map (fun wc => (wc.1, c * wc.2)))) u =
          c * heckeEval (heckeMulBasis q (mulW2 s1W2 w) h) u := ih _ h1lt _ rfl u
      have ihsu : heckeEval (heckeMulBasis q (mulW2 s1W2 w) (h.map (fun wc => (wc.1, c * wc.2)))) (mulW2 s1W2 u) =
          c * heckeEval (heckeMulBasis q (mulW2 s1W2 w) h) (mulW2 s1W2 u) := ih _ h1lt _ rfl _
      simp only [heckeEval_heckeMulS1, ihu, ihsu]
      split_ifs <;> ring
    · have ihu : heckeEval (heckeMulBasis q (mulW2 s0W2 w) (h.map (fun wc => (wc.1, c * wc.2)))) u =
          c * heckeEval (heckeMulBasis q (mulW2 s0W2 w) h) u := ih _ h0lt _ rfl u
      have ihsu : heckeEval (heckeMulBasis q (mulW2 s0W2 w) (h.map (fun wc => (wc.1, c * wc.2)))) (mulW2 s0W2 u) =
          c * heckeEval (heckeMulBasis q (mulW2 s0W2 w) h) (mulW2 s0W2 u) := ih _ h0lt _ rfl _
      simp only [heckeEval_heckeMulS0, ihu, ihsu]
      split_ifs <;> ring
    · exact heckeEval_scale c h u

lemma heckeEval_heckeMul (q : R) (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q h1 h2) u =
      (h1.map (fun wc => wc.2 * heckeEval (heckeMulBasis q wc.1 h2) u)).sum := by
  unfold heckeMul
  rw [heckeEval_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro wc _
  rw [heckeEval_scale]

lemma heckeMul_congr_left (q : R) {h1 h1' : List (W2 × R)} (h2 : List (W2 × R))
    (heq : heckeEval h1 = heckeEval h1') :
    heckeEval (heckeMul q h1 h2) = heckeEval (heckeMul q h1' h2) := by
  ext u
  rw [heckeEval_heckeMul, heckeEval_heckeMul]
  exact sum_map_eq_of_heckeEval_eq h1 h1' heq (fun w => heckeEval (heckeMulBasis q w h2) u)

lemma heckeMul_congr_right (q : R) (h1 : List (W2 × R)) {h2 h2' : List (W2 × R)}
    (heq : heckeEval h2 = heckeEval h2') :
    heckeEval (heckeMul q h1 h2) = heckeEval (heckeMul q h1 h2') := by
  ext u
  rw [heckeEval_heckeMul, heckeEval_heckeMul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro wc _
  rw [heckeMulBasis_congr q wc.1 heq]

lemma heckeMul_singleton_left (q : R) (w : W2) (h : List (W2 × R)) :
    heckeEval (heckeMul q [(w, 1)] h) = heckeEval (heckeMulBasis q w h) := by
  ext u
  simp [heckeEval_heckeMul]

lemma heckeMul_append_left (q : R) (h1 h1' h2 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q (h1 ++ h1') h2) u =
      heckeEval (heckeMul q h1 h2) u + heckeEval (heckeMul q h1' h2) u := by
  simp [heckeEval_heckeMul]

lemma heckeMul_append_right (q : R) (h1 h2 h2' : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q h1 (h2 ++ h2')) u =
      heckeEval (heckeMul q h1 h2) u + heckeEval (heckeMul q h1 h2') u := by
  simp only [heckeEval_heckeMul]
  induction h1 with
  | nil => simp
  | cons wc t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [heckeMulBasis_append, ih]
    ring

lemma heckeMul_scale_left (q c : R) (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q (h1.map (fun wc => (wc.1, c * wc.2))) h2) u =
      c * heckeEval (heckeMul q h1 h2) u := by
  simp only [heckeEval_heckeMul]
  induction h1 with
  | nil => simp
  | cons wc t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma heckeMul_scale_right (q c : R) (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q h1 (h2.map (fun wc => (wc.1, c * wc.2)))) u =
      c * heckeEval (heckeMul q h1 h2) u := by
  simp only [heckeEval_heckeMul]
  induction h1 with
  | nil => simp
  | cons wc t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [heckeMulBasis_scale, ih]
    ring

lemma heckeMul_one_left (q : R) (h : List (W2 × R)) :
    heckeEval (heckeMul q [(piW2 0 0, 1)] h) = heckeEval h := by
  rw [heckeMul_singleton_left]
  ext u
  have hlen : lenW2 (piW2 0 0) = 0 := rfl
  have hinv : invW2 (piW2 0 0) = piW2 0 0 := rfl
  rw [heckeMulBasis, if_pos hlen, heckeEval_map_mul_left, hinv, mulW2_one_left]

lemma heckeMulBasis_one_right (q : R) (w : W2) :
    heckeEval (heckeMulBasis q w [(piW2 0 0, 1)]) = heckeEval [(w, 1)] := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    unfold heckeMulBasis
    split_ifs with h0 h1lt h0lt
    · ext u; simp [mulW2_one_right]
    · rw [heckeMulS1_congr q (ih _ h1lt _ rfl)]
      ext u
      rw [heckeEval_heckeMulS1]
      have huw : mulW2 s1W2 (mulW2 s1W2 w) = w := by rw [← mulW2_assoc, s1W2_sq, mulW2_one_left]
      have hne : mulW2 s1W2 w ≠ w := fun h => by rw [h] at h1lt; omega
      by_cases hu : u = w
      · subst hu
        simp [h1lt, huw, hne, Ne.symm hne]
      · have hne2 : mulW2 s1W2 u ≠ mulW2 s1W2 w := by
          intro h; apply hu
          calc u = mulW2 s1W2 (mulW2 s1W2 u) := by rw [← mulW2_assoc, s1W2_sq, mulW2_one_left]
            _ = mulW2 s1W2 (mulW2 s1W2 w) := by rw [h]
            _ = w := huw
        by_cases hlt : lenW2 (mulW2 s1W2 u) < lenW2 u
        · rw [if_pos hlt]
          have hne3 : u ≠ mulW2 s1W2 w := by rintro rfl; rw [huw] at hlt; omega
          simp [hu, hne2, hne3]
        · rw [if_neg hlt]
          simp [hu, hne2]
    · rw [heckeMulS0_congr q (ih _ h0lt _ rfl)]
      ext u
      rw [heckeEval_heckeMulS0]
      have huw : mulW2 s0W2 (mulW2 s0W2 w) = w := by rw [← mulW2_assoc, s0W2_sq, mulW2_one_left]
      have hne : mulW2 s0W2 w ≠ w := fun h => by rw [h] at h0lt; omega
      by_cases hu : u = w
      · subst hu
        simp [h0lt, huw, hne, Ne.symm hne]
      · have hne2 : mulW2 s0W2 u ≠ mulW2 s0W2 w := by
          intro h; apply hu
          calc u = mulW2 s0W2 (mulW2 s0W2 u) := by rw [← mulW2_assoc, s0W2_sq, mulW2_one_left]
            _ = mulW2 s0W2 (mulW2 s0W2 w) := by rw [h]
            _ = w := huw
        by_cases hlt : lenW2 (mulW2 s0W2 u) < lenW2 u
        · rw [if_pos hlt]
          have hne3 : u ≠ mulW2 s0W2 w := by rintro rfl; rw [huw] at hlt; omega
          simp [hu, hne2, hne3]
        · rw [if_neg hlt]
          simp [hu, hne2]
    · exfalso
      rcases lenW2_pos_descent w (Nat.pos_of_ne_zero h0) with h | h
      · exact h1lt h
      · exact h0lt h

lemma heckeMul_one_right (q : R) (h : List (W2 × R)) :
    heckeEval (heckeMul q h [(piW2 0 0, 1)]) = heckeEval h := by
  ext u
  induction h with
  | nil => simp [heckeMul]
  | cons wc t ih =>
    rw [heckeEval_heckeMul]
    simp only [List.map_cons, List.sum_cons]
    rw [heckeMulBasis_one_right, ← heckeEval_heckeMul, ih]
    simp

lemma heckeMulS1_map_zero_len (q : R) {w : W2} (hw : lenW2 w = 0) (h : List (W2 × R)) :
    (w.1 = false →
      heckeEval (heckeMulS1 q (h.map (fun wc => (mulW2 w wc.1, wc.2)))) =
        heckeEval ((heckeMulS1 q h).map (fun wc => (mulW2 w wc.1, wc.2)))) ∧
    (w.1 = true →
      heckeEval (heckeMulS1 q (h.map (fun wc => (mulW2 w wc.1, wc.2)))) =
        heckeEval ((heckeMulS0 q h).map (fun wc => (mulW2 w wc.1, wc.2)))) := by
  have hconj := lenW2_zero_conj hw
  have hlen_inv : lenW2 (invW2 w) = 0 := by rw [lenW2_inv]; exact hw
  have hlen_u : ∀ u, lenW2 (mulW2 (invW2 w) u) = lenW2 u := fun u => lenW2_zero_mul_left hlen_inv u
  constructor
  · intro hwf
    ext u
    rw [heckeEval_heckeMulS1]
    simp only [heckeEval_map_mul_left]
    rw [heckeEval_heckeMulS1]
    have hs1_comm : mulW2 w s1W2 = mulW2 s1W2 w := by
      rcases hconj with ⟨_, h1, _⟩ | ⟨ht, _, _⟩
      · exact h1
      · rw [hwf] at ht; cases ht
    have hinv_s1 : mulW2 (invW2 w) (mulW2 s1W2 u) = mulW2 s1W2 (mulW2 (invW2 w) u) := by
      have : mulW2 (invW2 w) s1W2 = mulW2 s1W2 (invW2 w) := by
        calc mulW2 (invW2 w) s1W2
            = mulW2 (invW2 w) (mulW2 (mulW2 s1W2 w) (invW2 w)) := by
              rw [mulW2_assoc, mulW2_inv_right, mulW2_one_right]
          _ = mulW2 (invW2 w) (mulW2 (mulW2 w s1W2) (invW2 w)) := by rw [hs1_comm]
          _ = mulW2 (mulW2 (invW2 w) w) (mulW2 s1W2 (invW2 w)) := by simp only [mulW2_assoc]
          _ = mulW2 s1W2 (invW2 w) := by rw [mulW2_inv_left, mulW2_one_left]
      calc mulW2 (invW2 w) (mulW2 s1W2 u)
          = mulW2 (mulW2 (invW2 w) s1W2) u := by rw [← mulW2_assoc]
        _ = mulW2 (mulW2 s1W2 (invW2 w)) u := by rw [this]
        _ = mulW2 s1W2 (mulW2 (invW2 w) u) := by rw [mulW2_assoc]
    rw [hlen_u u, ← hinv_s1, hlen_u (mulW2 s1W2 u)]
  · intro hwt
    ext u
    rw [heckeEval_heckeMulS1]
    simp only [heckeEval_map_mul_left]
    rw [heckeEval_heckeMulS0]
    have hs_swap : mulW2 w s0W2 = mulW2 s1W2 w := by
      rcases hconj with ⟨hf, _, _⟩ | ⟨_, _, h2⟩
      · rw [hwt] at hf; cases hf
      · exact h2
    have hinv_s : mulW2 (invW2 w) (mulW2 s1W2 u) = mulW2 s0W2 (mulW2 (invW2 w) u) := by
      have : mulW2 (invW2 w) s1W2 = mulW2 s0W2 (invW2 w) := by
        calc mulW2 (invW2 w) s1W2
            = mulW2 (invW2 w) (mulW2 (mulW2 s1W2 w) (invW2 w)) := by
              rw [mulW2_assoc, mulW2_inv_right, mulW2_one_right]
          _ = mulW2 (invW2 w) (mulW2 (mulW2 w s0W2) (invW2 w)) := by rw [hs_swap]
          _ = mulW2 (mulW2 (invW2 w) w) (mulW2 s0W2 (invW2 w)) := by simp only [mulW2_assoc]
          _ = mulW2 s0W2 (invW2 w) := by rw [mulW2_inv_left, mulW2_one_left]
      calc mulW2 (invW2 w) (mulW2 s1W2 u)
          = mulW2 (mulW2 (invW2 w) s1W2) u := by rw [← mulW2_assoc]
        _ = mulW2 (mulW2 s0W2 (invW2 w)) u := by rw [this]
        _ = mulW2 s0W2 (mulW2 (invW2 w) u) := by rw [mulW2_assoc]
    rw [hlen_u u, ← hinv_s, hlen_u (mulW2 s1W2 u)]

lemma heckeMulS0_map_zero_len (q : R) {w : W2} (hw : lenW2 w = 0) (h : List (W2 × R)) :
    (w.1 = false →
      heckeEval (heckeMulS0 q (h.map (fun wc => (mulW2 w wc.1, wc.2)))) =
        heckeEval ((heckeMulS0 q h).map (fun wc => (mulW2 w wc.1, wc.2)))) ∧
    (w.1 = true →
      heckeEval (heckeMulS0 q (h.map (fun wc => (mulW2 w wc.1, wc.2)))) =
        heckeEval ((heckeMulS1 q h).map (fun wc => (mulW2 w wc.1, wc.2)))) := by
  have hconj := lenW2_zero_conj hw
  have hlen_inv : lenW2 (invW2 w) = 0 := by rw [lenW2_inv]; exact hw
  have hlen_u : ∀ u, lenW2 (mulW2 (invW2 w) u) = lenW2 u := fun u => lenW2_zero_mul_left hlen_inv u
  constructor
  · intro hwf
    ext u
    rw [heckeEval_heckeMulS0]
    simp only [heckeEval_map_mul_left]
    rw [heckeEval_heckeMulS0]
    have hs0_comm : mulW2 w s0W2 = mulW2 s0W2 w := by
      rcases hconj with ⟨_, _, h2⟩ | ⟨ht, _, _⟩
      · exact h2
      · rw [hwf] at ht; cases ht
    have hinv_s0 : mulW2 (invW2 w) (mulW2 s0W2 u) = mulW2 s0W2 (mulW2 (invW2 w) u) := by
      have : mulW2 (invW2 w) s0W2 = mulW2 s0W2 (invW2 w) := by
        calc mulW2 (invW2 w) s0W2
            = mulW2 (invW2 w) (mulW2 (mulW2 s0W2 w) (invW2 w)) := by
              rw [mulW2_assoc, mulW2_inv_right, mulW2_one_right]
          _ = mulW2 (invW2 w) (mulW2 (mulW2 w s0W2) (invW2 w)) := by rw [hs0_comm]
          _ = mulW2 (mulW2 (invW2 w) w) (mulW2 s0W2 (invW2 w)) := by simp only [mulW2_assoc]
          _ = mulW2 s0W2 (invW2 w) := by rw [mulW2_inv_left, mulW2_one_left]
      calc mulW2 (invW2 w) (mulW2 s0W2 u)
          = mulW2 (mulW2 (invW2 w) s0W2) u := by rw [← mulW2_assoc]
        _ = mulW2 (mulW2 s0W2 (invW2 w)) u := by rw [this]
        _ = mulW2 s0W2 (mulW2 (invW2 w) u) := by rw [mulW2_assoc]
    rw [hlen_u u, ← hinv_s0, hlen_u (mulW2 s0W2 u)]
  · intro hwt
    ext u
    rw [heckeEval_heckeMulS0]
    simp only [heckeEval_map_mul_left]
    rw [heckeEval_heckeMulS1]
    have hs_swap : mulW2 w s1W2 = mulW2 s0W2 w := by
      rcases hconj with ⟨hf, _, _⟩ | ⟨_, h1, _⟩
      · rw [hwt] at hf; cases hf
      · exact h1
    have hinv_s : mulW2 (invW2 w) (mulW2 s0W2 u) = mulW2 s1W2 (mulW2 (invW2 w) u) := by
      have : mulW2 (invW2 w) s0W2 = mulW2 s1W2 (invW2 w) := by
        calc mulW2 (invW2 w) s0W2
            = mulW2 (invW2 w) (mulW2 (mulW2 s0W2 w) (invW2 w)) := by
              rw [mulW2_assoc, mulW2_inv_right, mulW2_one_right]
          _ = mulW2 (invW2 w) (mulW2 (mulW2 w s1W2) (invW2 w)) := by rw [hs_swap]
          _ = mulW2 (mulW2 (invW2 w) w) (mulW2 s1W2 (invW2 w)) := by simp only [mulW2_assoc]
          _ = mulW2 s1W2 (invW2 w) := by rw [mulW2_inv_left, mulW2_one_left]
      calc mulW2 (invW2 w) (mulW2 s0W2 u)
          = mulW2 (mulW2 (invW2 w) s0W2) u := by rw [← mulW2_assoc]
        _ = mulW2 (mulW2 s1W2 (invW2 w)) u := by rw [this]
        _ = mulW2 s1W2 (mulW2 (invW2 w) u) := by rw [mulW2_assoc]
    rw [hlen_u u, ← hinv_s, hlen_u (mulW2 s0W2 u)]

lemma heckeMulBasis_zero_mul (q : R) {w : W2} (hw : lenW2 w = 0) (v : W2) (h : List (W2 × R)) :
    heckeEval (heckeMulBasis q (mulW2 w v) h) =
      heckeEval (heckeMulBasis q w (heckeMulBasis q v h)) := by
  have hzero : ∀ g, heckeEval (heckeMulBasis q w g) = heckeEval (g.map (fun wc => (mulW2 w wc.1, wc.2))) := by
    intro g; unfold heckeMulBasis; simp [hw]
  rw [hzero]
  induction hn : lenW2 v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    subst hn
    have hlen_wv : lenW2 (mulW2 w v) = lenW2 v := lenW2_zero_mul_left hw v
    conv_rhs => rw [heckeMulBasis]
    split_ifs with hv0 hvs1 hvs0
    · have hwv0 : lenW2 (mulW2 w v) = 0 := by rw [hlen_wv, hv0]
      conv_lhs => rw [heckeMulBasis]
      rw [if_pos hwv0]
      ext u
      simp only [List.map_map, Function.comp_def, mulW2_assoc]
    · have hconj := lenW2_zero_conj hw
      rcases hconj with ⟨hwf, hs1_c, _⟩ | ⟨hwt, _, hs0_c⟩
      · have hwv_n0 : lenW2 (mulW2 w v) ≠ 0 := by rw [hlen_wv]; exact hv0
        have hwv_s1 : lenW2 (mulW2 s1W2 (mulW2 w v)) < lenW2 (mulW2 w v) := by
          rw [← mulW2_assoc, ← hs1_c, mulW2_assoc, lenW2_zero_mul_left hw, hlen_wv]; exact hvs1
        conv_lhs => rw [heckeMulBasis]
        rw [if_neg hwv_n0, dif_pos hwv_s1]
        rw [← (heckeMulS1_map_zero_len q hw _).1 hwf]
        apply heckeMulS1_congr
        rw [← mulW2_assoc, ← hs1_c, mulW2_assoc]
        exact ih _ hvs1 _ rfl
      · have hwv_n0 : lenW2 (mulW2 w v) ≠ 0 := by rw [hlen_wv]; exact hv0
        have hwv_s1_not : ¬ lenW2 (mulW2 s1W2 (mulW2 w v)) < lenW2 (mulW2 w v) := by
          rw [← mulW2_assoc, ← hs0_c, mulW2_assoc, lenW2_zero_mul_left hw, hlen_wv]
          rcases v with ⟨_ | _, a, b⟩ <;> simp [lenW2, mulW2, s1W2, s0W2] at * <;> omega
        have hwv_s0 : lenW2 (mulW2 s0W2 (mulW2 w v)) < lenW2 (mulW2 w v) := by
          have := lenW2_pos_descent (mulW2 w v) (Nat.pos_of_ne_zero hwv_n0)
          exact this.resolve_left hwv_s1_not
        conv_lhs => rw [heckeMulBasis]
        rw [if_neg hwv_n0, dif_neg hwv_s1_not, dif_pos hwv_s0]
        rw [← (heckeMulS0_map_zero_len q hw _).2 hwt]
        apply heckeMulS0_congr
        have hs1_c' : mulW2 w s1W2 = mulW2 s0W2 w := by
          rcases lenW2_zero_conj hw with ⟨hf, _⟩ | ⟨_, h1, _⟩
          · rw [hwt] at hf; cases hf
          · exact h1
        rw [← mulW2_assoc, ← hs1_c', mulW2_assoc]
        exact ih _ hvs1 _ rfl
    · have hconj := lenW2_zero_conj hw
      rcases hconj with ⟨hwf, _, hs0_c⟩ | ⟨hwt, hs1_c, _⟩
      · have hwv_n0 : lenW2 (mulW2 w v) ≠ 0 := by rw [hlen_wv]; exact hv0
        have hwv_s1_not : ¬ lenW2 (mulW2 s1W2 (mulW2 w v)) < lenW2 (mulW2 w v) := by
          have : mulW2 w s1W2 = mulW2 s1W2 w := by
            rcases lenW2_zero_conj hw with ⟨_, h1, _⟩ | ⟨ht, _⟩
            · exact h1
            · rw [hwf] at ht; cases ht
          rw [← mulW2_assoc, ← this, mulW2_assoc, lenW2_zero_mul_left hw, hlen_wv]
          exact hvs1
        have hwv_s0 : lenW2 (mulW2 s0W2 (mulW2 w v)) < lenW2 (mulW2 w v) := by
          rw [← mulW2_assoc, ← hs0_c, mulW2_assoc, lenW2_zero_mul_left hw, hlen_wv]; exact hvs0
        conv_lhs => rw [heckeMulBasis]
        rw [if_neg hwv_n0, dif_neg hwv_s1_not, dif_pos hwv_s0]
        rw [← (heckeMulS0_map_zero_len q hw _).1 hwf]
        apply heckeMulS0_congr
        rw [← mulW2_assoc, ← hs0_c, mulW2_assoc]
        exact ih _ hvs0 _ rfl
      · have hwv_n0 : lenW2 (mulW2 w v) ≠ 0 := by rw [hlen_wv]; exact hv0
        have hwv_s1 : lenW2 (mulW2 s1W2 (mulW2 w v)) < lenW2 (mulW2 w v) := by
          have hs0_c' : mulW2 w s0W2 = mulW2 s1W2 w := by
            rcases lenW2_zero_conj hw with ⟨hf, _⟩ | ⟨_, _, h2⟩
            · rw [hwt] at hf; cases hf
            · exact h2
          rw [← mulW2_assoc, ← hs0_c', mulW2_assoc, lenW2_zero_mul_left hw, hlen_wv]; exact hvs0
        conv_lhs => rw [heckeMulBasis]
        rw [if_neg hwv_n0, dif_pos hwv_s1]
        rw [← (heckeMulS1_map_zero_len q hw _).2 hwt]
        apply heckeMulS1_congr
        have hs0_c' : mulW2 w s0W2 = mulW2 s1W2 w := by
          rcases lenW2_zero_conj hw with ⟨hf, _⟩ | ⟨_, _, h2⟩
          · rw [hwt] at hf; cases hf
          · exact h2
        rw [← mulW2_assoc, ← hs0_c', mulW2_assoc]
        exact ih _ hvs0 _ rfl
    · exfalso
      rcases lenW2_pos_descent v (Nat.pos_of_ne_zero hv0) with h1 | h1
      · exact hvs1 h1
      · exact hvs0 h1

lemma heckeMulBasis_s1_left (q : R) (v : W2) (h3 : List (W2 × R)) :
    heckeEval (heckeMul q (heckeMulS1 q [(v, 1)]) h3) =
      heckeEval (heckeMulS1 q (heckeMulBasis q v h3)) := by
  have heq : heckeEval (heckeMulS1 q [(v, 1)]) =
      heckeEval (if lenW2 (mulW2 s1W2 v) < lenW2 v then
        [(v, q - 1), (mulW2 s1W2 v, q)] else [(mulW2 s1W2 v, 1)]) := by
    ext u
    simp only [heckeMulS1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split_ifs <;> simp
  rw [heckeMul_congr_left q h3 heq]
  by_cases hv : lenW2 (mulW2 s1W2 v) < lenW2 v
  · rw [if_pos hv]
    have hv_n0 : lenW2 v ≠ 0 := by omega
    have hbasis_v : heckeMulBasis q v h3 = heckeMulS1 q (heckeMulBasis q (mulW2 s1W2 v) h3) := by
      conv_lhs => rw [heckeMulBasis]
      rw [if_neg hv_n0, dif_pos hv]
    rw [hbasis_v]
    ext u
    rw [heckeMulS1_sq]
    have hsplit : ([(v, q - 1), (mulW2 s1W2 v, q)] : List (W2 × R)) =
        [(v, q - 1)] ++ [(mulW2 s1W2 v, q)] := rfl
    rw [hsplit, heckeMul_append_left]
    simp only [heckeEval_heckeMul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hbasis_v]
  · rw [if_neg hv]
    rw [heckeMul_singleton_left]
    have hlen_sv : lenW2 (mulW2 s1W2 v) = lenW2 v + 1 := by
      have := lenW2_s1_mul v; omega
    have hsv_n0 : lenW2 (mulW2 s1W2 v) ≠ 0 := by omega
    have hsv_lt : lenW2 (mulW2 s1W2 (mulW2 s1W2 v)) < lenW2 (mulW2 s1W2 v) := by
      rw [← mulW2_assoc, s1W2_sq, mulW2_one_left]; omega
    conv_lhs => rw [heckeMulBasis]
    rw [if_neg hsv_n0, dif_pos hsv_lt, ← mulW2_assoc, s1W2_sq, mulW2_one_left]

lemma heckeMulBasis_s0_left (q : R) (v : W2) (h3 : List (W2 × R)) :
    heckeEval (heckeMul q (heckeMulS0 q [(v, 1)]) h3) =
      heckeEval (heckeMulS0 q (heckeMulBasis q v h3)) := by
  have heq : heckeEval (heckeMulS0 q [(v, 1)]) =
      heckeEval (if lenW2 (mulW2 s0W2 v) < lenW2 v then
        [(v, q - 1), (mulW2 s0W2 v, q)] else [(mulW2 s0W2 v, 1)]) := by
    ext u
    simp only [heckeMulS0, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split_ifs <;> simp
  rw [heckeMul_congr_left q h3 heq]
  by_cases hv : lenW2 (mulW2 s0W2 v) < lenW2 v
  · rw [if_pos hv]
    have hv_n0 : lenW2 v ≠ 0 := by omega
    have hv_s1_not : ¬ lenW2 (mulW2 s1W2 v) < lenW2 v := by
      rcases v with ⟨_ | _, a, b⟩ <;> simp [lenW2, mulW2, s1W2, s0W2] at * <;> omega
    have hbasis_v : heckeMulBasis q v h3 = heckeMulS0 q (heckeMulBasis q (mulW2 s0W2 v) h3) := by
      conv_lhs => rw [heckeMulBasis]
      rw [if_neg hv_n0, dif_neg hv_s1_not, dif_pos hv]
    rw [hbasis_v]
    ext u
    rw [heckeMulS0_sq]
    have hsplit : ([(v, q - 1), (mulW2 s0W2 v, q)] : List (W2 × R)) =
        [(v, q - 1)] ++ [(mulW2 s0W2 v, q)] := rfl
    rw [hsplit, heckeMul_append_left]
    simp only [heckeEval_heckeMul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hbasis_v]
  · rw [if_neg hv]
    rw [heckeMul_singleton_left]
    have hlen_sv : lenW2 (mulW2 s0W2 v) = lenW2 v + 1 := by
      have := lenW2_s0_mul v; omega
    have hsv_n0 : lenW2 (mulW2 s0W2 v) ≠ 0 := by omega
    have hsv_s1_not : ¬ lenW2 (mulW2 s1W2 (mulW2 s0W2 v)) < lenW2 (mulW2 s0W2 v) := by
      rcases v with ⟨_ | _, a, b⟩ <;> simp [lenW2, mulW2, s1W2, s0W2] at * <;> omega
    have hsv_lt : lenW2 (mulW2 s0W2 (mulW2 s0W2 v)) < lenW2 (mulW2 s0W2 v) := by
      rw [← mulW2_assoc, s0W2_sq, mulW2_one_left]; omega
    conv_lhs => rw [heckeMulBasis]
    rw [if_neg hsv_n0, dif_neg hsv_s1_not, dif_pos hsv_lt, ← mulW2_assoc, s0W2_sq, mulW2_one_left]

lemma heckeMul_s1_left (q : R) (h h3 : List (W2 × R)) :
    heckeEval (heckeMul q (heckeMulS1 q h) h3) =
      heckeEval (heckeMulS1 q (heckeMul q h h3)) := by
  induction h with
  | nil =>
    ext u
    simp [heckeMulS1, heckeMul]
  | cons wc t ih =>
    rcases wc with ⟨w, c⟩
    have hcons : ((w, c) :: t : List (W2 × R)) = [(w, c)] ++ t := rfl
    have heq_w : [(w, c)] = ([(w, 1)] : List (W2 × R)).map (fun p => (p.1, c * p.2)) := by simp
    have h1 : heckeEval (heckeMulS1 q ((w, c) :: t)) =
        heckeEval ((heckeMulS1 q [(w, 1)]).map (fun p => (p.1, c * p.2)) ++ heckeMulS1 q t) := by
      ext u
      rw [hcons, heckeMulS1_append, heckeEval_append, heckeEval_heckeMulS1 (h := [(w, c)]),
        heckeEval_scale, heckeEval_heckeMulS1 (h := [(w, 1)])]
      have hsc : ∀ u', heckeEval ([(w, c)] : List (W2 × R)) u' =
          c * heckeEval ([(w, 1)] : List (W2 × R)) u' := fun u' => by simp
      simp only [hsc]
      split_ifs <;> ring
    rw [heckeMul_congr_left q h3 h1]
    ext u
    rw [heckeMul_append_left, heckeMul_scale_left, ih]
    have hr : heckeEval (heckeMul q ([(w, c)] ++ t) h3) =
        heckeEval (heckeMul q [(w, c)] h3 ++ heckeMul q t h3) := by
      ext u'; rw [heckeEval_append, heckeMul_append_left]
    rw [hcons, congrFun (heckeMulS1_congr q hr) u, heckeMulS1_append]
    have hsc2 : heckeEval (heckeMul q [(w, c)] h3) =
        heckeEval ((heckeMul q [(w, 1)] h3).map (fun p => (p.1, c * p.2))) := by
      ext u'
      rw [heckeEval_scale, heq_w, heckeMul_scale_left]
    rw [heckeMulS1_congr q hsc2, heckeMulS1_scale]
    rw [congrFun (heckeMulBasis_s1_left q w h3) u,
      congrFun (heckeMulS1_congr q (heckeMul_singleton_left q w h3)) u]

lemma heckeMul_s0_left (q : R) (h h3 : List (W2 × R)) :
    heckeEval (heckeMul q (heckeMulS0 q h) h3) =
      heckeEval (heckeMulS0 q (heckeMul q h h3)) := by
  induction h with
  | nil =>
    ext u
    simp [heckeMulS0, heckeMul]
  | cons wc t ih =>
    rcases wc with ⟨w, c⟩
    have hcons : ((w, c) :: t : List (W2 × R)) = [(w, c)] ++ t := rfl
    have heq_w : [(w, c)] = ([(w, 1)] : List (W2 × R)).map (fun p => (p.1, c * p.2)) := by simp
    have h1 : heckeEval (heckeMulS0 q ((w, c) :: t)) =
        heckeEval ((heckeMulS0 q [(w, 1)]).map (fun p => (p.1, c * p.2)) ++ heckeMulS0 q t) := by
      ext u
      rw [hcons, heckeMulS0_append, heckeEval_append, heckeEval_heckeMulS0 (h := [(w, c)]),
        heckeEval_scale, heckeEval_heckeMulS0 (h := [(w, 1)])]
      have hsc : ∀ u', heckeEval ([(w, c)] : List (W2 × R)) u' =
          c * heckeEval ([(w, 1)] : List (W2 × R)) u' := fun u' => by simp
      simp only [hsc]
      split_ifs <;> ring
    rw [heckeMul_congr_left q h3 h1]
    ext u
    rw [heckeMul_append_left, heckeMul_scale_left, ih]
    have hr : heckeEval (heckeMul q ([(w, c)] ++ t) h3) =
        heckeEval (heckeMul q [(w, c)] h3 ++ heckeMul q t h3) := by
      ext u'; rw [heckeEval_append, heckeMul_append_left]
    rw [hcons, congrFun (heckeMulS0_congr q hr) u, heckeMulS0_append]
    have hsc2 : heckeEval (heckeMul q [(w, c)] h3) =
        heckeEval ((heckeMul q [(w, 1)] h3).map (fun p => (p.1, c * p.2))) := by
      ext u'
      rw [heckeEval_scale, heq_w, heckeMul_scale_left]
    rw [heckeMulS0_congr q hsc2, heckeMulS0_scale]
    rw [congrFun (heckeMulBasis_s0_left q w h3) u,
      congrFun (heckeMulS0_congr q (heckeMul_singleton_left q w h3)) u]

lemma heckeMul_basis_assoc (q : R) (w : W2) (h2 h3 : List (W2 × R)) :
    heckeEval (heckeMul q (heckeMulBasis q w h2) h3) =
      heckeEval (heckeMulBasis q w (heckeMul q h2 h3)) := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    by_cases hw0 : lenW2 w = 0
    · ext u
      rw [heckeEval_heckeMul]
      have hw_map : heckeMulBasis q w h2 = h2.map (fun wc => (mulW2 w wc.1, wc.2)) := by
        unfold heckeMulBasis; simp [hw0]
      have hw_rhs : ∀ g u', heckeEval (heckeMulBasis q w g) u' =
          heckeEval g (mulW2 (invW2 w) u') := by
        intro g u'; unfold heckeMulBasis; simp [hw0, heckeEval_map_mul_left]
      rw [hw_map, hw_rhs, heckeEval_heckeMul]
      clear ih hw_map
      induction h2 with
      | nil => simp
      | cons wc t iht =>
        simp only [List.map_cons, List.sum_cons, iht, heckeMulBasis_zero_mul q hw0, hw_rhs]
    · have hw_step : ∀ g, heckeMulBasis q w g =
          if _ : lenW2 (mulW2 s1W2 w) < lenW2 w then
            heckeMulS1 q (heckeMulBasis q (mulW2 s1W2 w) g)
          else if _ : lenW2 (mulW2 s0W2 w) < lenW2 w then
            heckeMulS0 q (heckeMulBasis q (mulW2 s0W2 w) g)
          else g := by
        intro g; conv_lhs => rw [heckeMulBasis]
        simp [hw0]
      rw [hw_step h2, hw_step (heckeMul q h2 h3)]
      split_ifs with hws1 hws0
      · rw [heckeMul_s1_left, heckeMulS1_congr q (ih _ hws1 _ rfl)]
      · rw [heckeMul_s0_left, heckeMulS0_congr q (ih _ hws0 _ rfl)]
      · exfalso
        rcases lenW2_pos_descent w (Nat.pos_of_ne_zero hw0) with h | h
        · exact hws1 h
        · exact hws0 h

lemma heckeMul_assoc (q : R) (h1 h2 h3 : List (W2 × R)) :
    heckeEval (heckeMul q (heckeMul q h1 h2) h3) =
      heckeEval (heckeMul q h1 (heckeMul q h2 h3)) := by
  induction h1 with
  | nil => ext u; simp [heckeMul]
  | cons wc t ih =>
    rcases wc with ⟨w, c⟩
    have hcons : ((w, c) :: t : List (W2 × R)) = [(w, c)] ++ t := rfl
    have heq_w : [(w, c)] = ([(w, 1)] : List (W2 × R)).map (fun p => (p.1, c * p.2)) := by simp
    ext u
    rw [hcons, heckeMul_append_left]
    have hl : heckeEval (heckeMul q (heckeMul q [(w, c)] h2 ++ heckeMul q t h2) h3) u =
        heckeEval (heckeMul q (heckeMul q [(w, c)] h2) h3) u +
        heckeEval (heckeMul q (heckeMul q t h2) h3) u :=
      heckeMul_append_left q (heckeMul q [(w, c)] h2) (heckeMul q t h2) h3 u
    have hc1 : heckeEval (heckeMul q [(w, c)] h2) =
        heckeEval ((heckeMulBasis q w h2).map (fun p => (p.1, c * p.2))) := by
      ext u'; rw [heckeEval_scale, heq_w, heckeMul_scale_left, heckeMul_singleton_left]
    have hmul_c : heckeEval (heckeMul q (heckeMul q [(w, c)] h2) h3) u =
        c * heckeEval (heckeMul q (heckeMulBasis q w h2) h3) u := by
      rw [heckeMul_congr_left q h3 hc1, heckeMul_scale_left]
    have hmul_c' : heckeEval (heckeMul q [(w, c)] (heckeMul q h2 h3)) u =
        c * heckeEval (heckeMulBasis q w (heckeMul q h2 h3)) u := by
      rw [heq_w, heckeMul_scale_left, heckeMul_singleton_left]
    have hsum : heckeEval (heckeMul q ([(w, c)] ++ t) h2) =
        heckeEval (heckeMul q [(w, c)] h2 ++ heckeMul q t h2) := by
      ext u'; rw [heckeEval_append, heckeMul_append_left]
    rw [congrFun (heckeMul_congr_left q h3 hsum) u, hl, hmul_c, hmul_c',
      congrFun (heckeMul_basis_assoc q w h2 h3) u, congrFun ih u]

end HeckeAlgebra

section MainParts

lemma part1_len_add (R : Type) [CommRing R] (q : R) (w1 w2 : W2)
    (hlen : lenW2 (mulW2 w1 w2) = lenW2 w1 + lenW2 w2) :
    heckeEval (heckeMul q [(w1, 1)] [(w2, 1)]) = heckeEval [(mulW2 w1 w2, 1)] := by
  rw [heckeMul_singleton_left]
  induction hn : lenW2 w1 using Nat.strong_induction_on generalizing w1 with
  | _ n ih =>
    subst hn
    unfold heckeMulBasis
    split_ifs with h0 h1lt h0lt
    · ext u; simp
    · have ih_w : heckeEval (heckeMulBasis q (mulW2 s1W2 w1) [(w2, 1)]) =
          heckeEval [(mulW2 (mulW2 s1W2 w1) w2, 1)] := by
        apply ih _ h1lt _ _ rfl
        have hsub := lenW2_subadd (mulW2 s1W2 w1) w2
        have hs1w : lenW2 (mulW2 s1W2 w1) + 1 = lenW2 w1 := by
          have := lenW2_s1_mul w1; omega
        have hstep := lenW2_s1_mul (mulW2 w1 w2)
        rw [← mulW2_assoc] at hstep
        omega
      rw [heckeMulS1_congr q ih_w]
      have hmul : mulW2 s1W2 (mulW2 (mulW2 s1W2 w1) w2) = mulW2 w1 w2 := by
        rw [← mulW2_assoc, ← mulW2_assoc, s1W2_sq, mulW2_one_left]
      have hnot : ¬ lenW2 (mulW2 s1W2 (mulW2 (mulW2 s1W2 w1) w2)) <
          lenW2 (mulW2 (mulW2 s1W2 w1) w2) := by
        have hs1w : lenW2 (mulW2 s1W2 w1) + 1 = lenW2 w1 := by
          have := lenW2_s1_mul w1; omega
        have hsub := lenW2_subadd (mulW2 s1W2 w1) w2
        rw [hmul]
        omega
      ext u
      simp only [heckeMulS1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [if_neg hnot, hmul]
    · have ih_w : heckeEval (heckeMulBasis q (mulW2 s0W2 w1) [(w2, 1)]) =
          heckeEval [(mulW2 (mulW2 s0W2 w1) w2, 1)] := by
        apply ih _ h0lt _ _ rfl
        have hsub := lenW2_subadd (mulW2 s0W2 w1) w2
        have hs0w : lenW2 (mulW2 s0W2 w1) + 1 = lenW2 w1 := by
          have := lenW2_s0_mul w1; omega
        have hstep := lenW2_s0_mul (mulW2 w1 w2)
        rw [← mulW2_assoc] at hstep
        omega
      rw [heckeMulS0_congr q ih_w]
      have hmul : mulW2 s0W2 (mulW2 (mulW2 s0W2 w1) w2) = mulW2 w1 w2 := by
        rw [← mulW2_assoc, ← mulW2_assoc, s0W2_sq, mulW2_one_left]
      have hnot : ¬ lenW2 (mulW2 s0W2 (mulW2 (mulW2 s0W2 w1) w2)) <
          lenW2 (mulW2 (mulW2 s0W2 w1) w2) := by
        have hs0w : lenW2 (mulW2 s0W2 w1) + 1 = lenW2 w1 := by
          have := lenW2_s0_mul w1; omega
        have hsub := lenW2_subadd (mulW2 s0W2 w1) w2
        rw [hmul]
        omega
      ext u
      simp only [heckeMulS0, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [if_neg hnot, hmul]
    · exfalso
      rcases lenW2_pos_descent w1 (Nat.pos_of_ne_zero h0) with h | h
      · exact h1lt h
      · exact h0lt h

lemma part1_concrete (R : Type) [CommRing R] (q : R) :
    (heckeEval (heckeMul q [(s1W2, 1)] [(s1W2, 1)]) =
      heckeEval [(s1W2, q - 1), (piW2 0 0, q)]) ∧
    (heckeEval (heckeMul q [(s0W2, 1)] [(s0W2, 1)]) =
      heckeEval [(s0W2, q - 1), (piW2 0 0, q)]) ∧
    (heckeEval (heckeMul q (heckeMul q [(omW2, 1)] [(s1W2, 1)]) [(omInvW2, 1)]) =
      heckeEval [(s0W2, 1)]) ∧
    (heckeEval (heckeMul q (heckeMul q [(omW2, 1)] [(s0W2, 1)]) [(omInvW2, 1)]) =
      heckeEval [(s1W2, 1)]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heckeMul_singleton_left]
    have h1 : heckeMulBasis q s1W2 [(s1W2, (1 : R))] =
        heckeMulS1 q (heckeMulBasis q (piW2 0 0) [(s1W2, 1)]) := by
      rw [heckeMulBasis, if_neg (by decide), dif_pos (by decide), s1W2_sq]
    have h2 : heckeMulBasis q (piW2 0 0) [(s1W2, (1 : R))] = [(s1W2, 1)] := by
      have hl0 : lenW2 (piW2 0 0) = 0 := rfl
      rw [heckeMulBasis]; simp [hl0, mulW2_one_left]
    have h3 : heckeMulS1 q [(s1W2, (1 : R))] = [(s1W2, 1 * (q - 1)), (piW2 0 0, 1 * q)] := by
      have hl1 : lenW2 s1W2 = 1 := rfl
      have hl0 : lenW2 (mulW2 s1W2 s1W2) = 0 := rfl
      simp [heckeMulS1, hl1, hl0]; rfl
    rw [h1, h2, h3]
    ext u; simp only [heckeEval_cons, heckeEval_nil, add_zero, one_mul]
  · rw [heckeMul_singleton_left]
    have h1 : heckeMulBasis q s0W2 [(s0W2, (1 : R))] =
        heckeMulS0 q (heckeMulBasis q (piW2 0 0) [(s0W2, 1)]) := by
      rw [heckeMulBasis, if_neg (by decide), dif_neg (by decide), dif_pos (by decide), s0W2_sq]
    have h2 : heckeMulBasis q (piW2 0 0) [(s0W2, (1 : R))] = [(s0W2, 1)] := by
      have hl0 : lenW2 (piW2 0 0) = 0 := rfl
      rw [heckeMulBasis]; simp [hl0, mulW2_one_left]
    have h3 : heckeMulS0 q [(s0W2, (1 : R))] = [(s0W2, 1 * (q - 1)), (piW2 0 0, 1 * q)] := by
      have hl1 : lenW2 s0W2 = 1 := rfl
      have hl0 : lenW2 (mulW2 s0W2 s0W2) = 0 := rfl
      simp [heckeMulS0, hl1, hl0]; rfl
    rw [h1, h2, h3]
    ext u; simp only [heckeEval_cons, heckeEval_nil, add_zero, one_mul]
  · rw [heckeMul_congr_left q _ (part1_len_add R q omW2 s1W2 rfl),
      part1_len_add R q _ omInvW2 rfl]
    rfl
  · rw [heckeMul_congr_left q _ (part1_len_add R q omW2 s0W2 rfl),
      part1_len_add R q _ omInvW2 rfl]
    rfl

lemma s1_inv_identities (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1) :
    heckeEval (heckeMul q [(s1W2, 1)] [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) =
      heckeEval [(piW2 0 0, 1)] ∧
    heckeEval (heckeMul q [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] [(s1W2, 1)]) =
      heckeEval [(piW2 0 0, 1)] := by
  have hq' : qInv * q = 1 := by rw [mul_comm, hq]
  have hsplit : ([(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] : List (W2 × R)) =
      ([(s1W2, 1)] : List (W2 × R)).map (fun p => (p.1, qInv * p.2)) ++
      ([(piW2 0 0, 1)] : List (W2 × R)).map (fun p => (p.1, -(qInv * (q - 1)) * p.2)) := by simp
  have hne : s1W2 ≠ piW2 0 0 := by decide
  constructor <;> ext u
  · rw [hsplit, heckeMul_append_right, heckeMul_scale_right, heckeMul_scale_right,
      (part1_concrete R q).1, heckeMul_one_right]
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    by_cases hu1 : u = s1W2
    · subst hu1; simp [hne]
    · by_cases hu2 : u = piW2 0 0
      · subst hu2; simp [hu1, hq']
      · simp [hu1, hu2]
  · rw [hsplit, heckeMul_append_left, heckeMul_scale_left, heckeMul_scale_left,
      (part1_concrete R q).1, heckeMul_one_left]
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    by_cases hu1 : u = s1W2
    · subst hu1; simp [hne]
    · by_cases hu2 : u = piW2 0 0
      · subst hu2; simp [hu1, hq']
      · simp [hu1, hu2]

lemma s0_inv_identities (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1) :
    heckeEval (heckeMul q [(s0W2, 1)] [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) =
      heckeEval [(piW2 0 0, 1)] ∧
    heckeEval (heckeMul q [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] [(s0W2, 1)]) =
      heckeEval [(piW2 0 0, 1)] := by
  have hq' : qInv * q = 1 := by rw [mul_comm, hq]
  have hsplit : ([(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] : List (W2 × R)) =
      ([(s0W2, 1)] : List (W2 × R)).map (fun p => (p.1, qInv * p.2)) ++
      ([(piW2 0 0, 1)] : List (W2 × R)).map (fun p => (p.1, -(qInv * (q - 1)) * p.2)) := by simp
  have hne : s0W2 ≠ piW2 0 0 := by decide
  constructor <;> ext u
  · rw [hsplit, heckeMul_append_right, heckeMul_scale_right, heckeMul_scale_right,
      (part1_concrete R q).2.1, heckeMul_one_right]
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    by_cases hu1 : u = s0W2
    · subst hu1; simp [hne]
    · by_cases hu2 : u = piW2 0 0
      · subst hu2; simp [hu1, hq']
      · simp [hu1, hu2]
  · rw [hsplit, heckeMul_append_left, heckeMul_scale_left, heckeMul_scale_left,
      (part1_concrete R q).2.1, heckeMul_one_left]
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    by_cases hu1 : u = s0W2
    · subst hu1; simp [hne]
    · by_cases hu2 : u = piW2 0 0
      · subst hu2; simp [hu1, hq']
      · simp [hu1, hu2]

lemma part2_inv (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1) (w : W2) :
    heckeEval (heckeMul q [(w, 1)] (invBasis q qInv w)) = heckeEval [(piW2 0 0, 1)] ∧
    heckeEval (heckeMul q (invBasis q qInv w) [(w, 1)]) = heckeEval [(piW2 0 0, 1)] := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    unfold invBasis
    split_ifs with h0 h1lt h0lt
    · have h1 : lenW2 (mulW2 w (invW2 w)) = lenW2 w + lenW2 (invW2 w) := by
        rw [mulW2_inv_right, lenW2_inv, h0]; rfl
      have h2 : lenW2 (mulW2 (invW2 w) w) = lenW2 (invW2 w) + lenW2 w := by
        rw [mulW2_inv_left, lenW2_inv, h0]; rfl
      constructor
      · rw [part1_len_add R q w (invW2 w) h1, mulW2_inv_right]
      · rw [part1_len_add R q (invW2 w) w h2, mulW2_inv_left]
    · have ih' := ih _ h1lt _ rfl
      have hlen_w : lenW2 w = lenW2 s1W2 + lenW2 (mulW2 s1W2 w) := by
        have := lenW2_s1_mul w
        have hs1 : lenW2 s1W2 = 1 := rfl
        omega
      have hw_split : heckeEval [(w, 1)] =
          heckeEval (heckeMul q [(s1W2, 1)] [(mulW2 s1W2 w, 1)]) := by
        have hmul : mulW2 s1W2 (mulW2 s1W2 w) = w := by rw [← mulW2_assoc, s1W2_sq, mulW2_one_left]
        rw [part1_len_add R q s1W2 (mulW2 s1W2 w) (by rw [hmul]; exact hlen_w), hmul]
      have hs1_inv := s1_inv_identities R q qInv hq
      constructor
      · calc heckeEval (heckeMul q [(w, 1)] (heckeMul q (invBasis q qInv (mulW2 s1W2 w))
                [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]))
            = heckeEval (heckeMul q (heckeMul q [(s1W2, 1)] [(mulW2 s1W2 w, 1)])
                (heckeMul q (invBasis q qInv (mulW2 s1W2 w))
                  [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))])) :=
              heckeMul_congr_left q _ hw_split
          _ = heckeEval (heckeMul q [(s1W2, 1)]
                (heckeMul q [(mulW2 s1W2 w, 1)]
                  (heckeMul q (invBasis q qInv (mulW2 s1W2 w))
                    [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]))) :=
              heckeMul_assoc q _ _ _
          _ = heckeEval (heckeMul q [(s1W2, 1)]
                (heckeMul q (heckeMul q [(mulW2 s1W2 w, 1)] (invBasis q qInv (mulW2 s1W2 w)))
                  [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))])) :=
              heckeMul_congr_right q _ (heckeMul_assoc q _ _ _).symm
          _ = heckeEval (heckeMul q [(s1W2, 1)]
                (heckeMul q [(piW2 0 0, 1)] [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))])) :=
              heckeMul_congr_right q _ (heckeMul_congr_left q _ ih'.1)
          _ = heckeEval (heckeMul q [(s1W2, 1)] [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) :=
              heckeMul_congr_right q _ (heckeMul_one_left q _)
          _ = heckeEval [(piW2 0 0, 1)] := hs1_inv.1
      · calc heckeEval (heckeMul q (heckeMul q (invBasis q qInv (mulW2 s1W2 w))
                [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) [(w, 1)])
            = heckeEval (heckeMul q (heckeMul q (invBasis q qInv (mulW2 s1W2 w))
                [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))])
                (heckeMul q [(s1W2, 1)] [(mulW2 s1W2 w, 1)])) :=
              heckeMul_congr_right q _ hw_split
          _ = heckeEval (heckeMul q (invBasis q qInv (mulW2 s1W2 w))
                (heckeMul q [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]
                  (heckeMul q [(s1W2, 1)] [(mulW2 s1W2 w, 1)]))) :=
              heckeMul_assoc q _ _ _
          _ = heckeEval (heckeMul q (invBasis q qInv (mulW2 s1W2 w))
                (heckeMul q (heckeMul q [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] [(s1W2, 1)])
                  [(mulW2 s1W2 w, 1)])) :=
              heckeMul_congr_right q _ (heckeMul_assoc q _ _ _).symm
          _ = heckeEval (heckeMul q (invBasis q qInv (mulW2 s1W2 w))
                (heckeMul q [(piW2 0 0, 1)] [(mulW2 s1W2 w, 1)])) :=
              heckeMul_congr_right q _ (heckeMul_congr_left q _ hs1_inv.2)
          _ = heckeEval (heckeMul q (invBasis q qInv (mulW2 s1W2 w)) [(mulW2 s1W2 w, 1)]) :=
              heckeMul_congr_right q _ (heckeMul_one_left q _)
          _ = heckeEval [(piW2 0 0, 1)] := ih'.2
    · have ih' := ih _ h0lt _ rfl
      have hlen_w : lenW2 w = lenW2 s0W2 + lenW2 (mulW2 s0W2 w) := by
        have := lenW2_s0_mul w
        have hs0 : lenW2 s0W2 = 1 := rfl
        omega
      have hw_split : heckeEval [(w, 1)] =
          heckeEval (heckeMul q [(s0W2, 1)] [(mulW2 s0W2 w, 1)]) := by
        have hmul : mulW2 s0W2 (mulW2 s0W2 w) = w := by rw [← mulW2_assoc, s0W2_sq, mulW2_one_left]
        rw [part1_len_add R q s0W2 (mulW2 s0W2 w) (by rw [hmul]; exact hlen_w), hmul]
      have hs0_inv := s0_inv_identities R q qInv hq
      constructor
      · calc heckeEval (heckeMul q [(w, 1)] (heckeMul q (invBasis q qInv (mulW2 s0W2 w))
                [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]))
            = heckeEval (heckeMul q (heckeMul q [(s0W2, 1)] [(mulW2 s0W2 w, 1)])
                (heckeMul q (invBasis q qInv (mulW2 s0W2 w))
                  [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))])) :=
              heckeMul_congr_left q _ hw_split
          _ = heckeEval (heckeMul q [(s0W2, 1)]
                (heckeMul q [(mulW2 s0W2 w, 1)]
                  (heckeMul q (invBasis q qInv (mulW2 s0W2 w))
                    [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]))) :=
              heckeMul_assoc q _ _ _
          _ = heckeEval (heckeMul q [(s0W2, 1)]
                (heckeMul q (heckeMul q [(mulW2 s0W2 w, 1)] (invBasis q qInv (mulW2 s0W2 w)))
                  [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))])) :=
              heckeMul_congr_right q _ (heckeMul_assoc q _ _ _).symm
          _ = heckeEval (heckeMul q [(s0W2, 1)]
                (heckeMul q [(piW2 0 0, 1)] [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))])) :=
              heckeMul_congr_right q _ (heckeMul_congr_left q _ ih'.1)
          _ = heckeEval (heckeMul q [(s0W2, 1)] [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) :=
              heckeMul_congr_right q _ (heckeMul_one_left q _)
          _ = heckeEval [(piW2 0 0, 1)] := hs0_inv.1
      · calc heckeEval (heckeMul q (heckeMul q (invBasis q qInv (mulW2 s0W2 w))
                [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) [(w, 1)])
            = heckeEval (heckeMul q (heckeMul q (invBasis q qInv (mulW2 s0W2 w))
                [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))])
                (heckeMul q [(s0W2, 1)] [(mulW2 s0W2 w, 1)])) :=
              heckeMul_congr_right q _ hw_split
          _ = heckeEval (heckeMul q (invBasis q qInv (mulW2 s0W2 w))
                (heckeMul q [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]
                  (heckeMul q [(s0W2, 1)] [(mulW2 s0W2 w, 1)]))) :=
              heckeMul_assoc q _ _ _
          _ = heckeEval (heckeMul q (invBasis q qInv (mulW2 s0W2 w))
                (heckeMul q (heckeMul q [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] [(s0W2, 1)])
                  [(mulW2 s0W2 w, 1)])) :=
              heckeMul_congr_right q _ (heckeMul_assoc q _ _ _).symm
          _ = heckeEval (heckeMul q (invBasis q qInv (mulW2 s0W2 w))
                (heckeMul q [(piW2 0 0, 1)] [(mulW2 s0W2 w, 1)])) :=
              heckeMul_congr_right q _ (heckeMul_congr_left q _ hs0_inv.2)
          _ = heckeEval (heckeMul q (invBasis q qInv (mulW2 s0W2 w)) [(mulW2 s0W2 w, 1)]) :=
              heckeMul_congr_right q _ (heckeMul_one_left q _)
          _ = heckeEval [(piW2 0 0, 1)] := ih'.2
    · exfalso
      rcases lenW2_pos_descent w (Nat.pos_of_ne_zero h0) with h | h
      · exact h1lt h
      · exact h0lt h

lemma heckeMul_basis_s1Inv (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1) (v : W2) :
    heckeEval (heckeMul q [(v, 1)] [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) =
      if lenW2 (mulW2 v s1W2) < lenW2 v then
        heckeEval [(mulW2 v s1W2, 1)]
      else
        heckeEval [(mulW2 v s1W2, qInv), (v, -(qInv * (q - 1)))] := by
  have hq' : qInv * q = 1 := by rw [mul_comm, hq]
  have hsplit : ([(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] : List (W2 × R)) =
      ([(s1W2, 1)] : List (W2 × R)).map (fun p => (p.1, qInv * p.2)) ++
      ([(piW2 0 0, 1)] : List (W2 × R)).map (fun p => (p.1, -(qInv * (q - 1)) * p.2)) := by
    simp
  have hlin : heckeEval (heckeMul q [(v, 1)] [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) =
      fun u => qInv * heckeEval (heckeMul q [(v, 1)] [(s1W2, 1)]) u +
        (-(qInv * (q - 1))) * heckeEval [(v, 1)] u := by
    ext u
    rw [hsplit, heckeMul_append_right, heckeMul_scale_right, heckeMul_scale_right, heckeMul_one_right]
  rw [hlin]
  by_cases hv : lenW2 (mulW2 v s1W2) < lenW2 v
  · rw [if_pos hv]
    have hv_len : lenW2 v = lenW2 (mulW2 v s1W2) + lenW2 s1W2 := by
      have := lenW2_mul_s1 v; have hs1 : lenW2 s1W2 = 1 := rfl; omega
    have hv_eq : heckeEval [(v, 1)] =
        heckeEval (heckeMul q [(mulW2 v s1W2, 1)] [(s1W2, 1)]) := by
      have hmul : mulW2 (mulW2 v s1W2) s1W2 = v := by rw [mulW2_assoc, s1W2_sq, mulW2_one_right]
      rw [part1_len_add R q (mulW2 v s1W2) s1W2 (by rw [hmul]; exact hv_len), hmul]
    have hmul_s1 : heckeEval (heckeMul q [(v, 1)] [(s1W2, 1)]) =
        heckeEval [(v, q - 1), (mulW2 v s1W2, q)] := by
      rw [heckeMul_congr_left q _ hv_eq, heckeMul_assoc,
        heckeMul_congr_right q _ (part1_concrete R q).1]
      have hsp : ([(s1W2, q - 1), (piW2 0 0, q)] : List (W2 × R)) =
          ([(s1W2, 1)] : List (W2 × R)).map (fun p => (p.1, (q - 1) * p.2)) ++
          ([(piW2 0 0, 1)] : List (W2 × R)).map (fun p => (p.1, q * p.2)) := by simp
      ext u
      rw [hsp, heckeMul_append_right, heckeMul_scale_right, heckeMul_scale_right,
        heckeMul_one_right, ← hv_eq]
      simp; try ring
    ext u
    rw [hmul_s1]
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    have hne : mulW2 v s1W2 ≠ v := by
      intro h; rw [h] at hv; omega
    by_cases hu1 : u = v
    · subst hu1; simp [Ne.symm hne]
    · by_cases hu2 : u = mulW2 v s1W2
      · subst hu2; simp [hu1, hq']
      · simp [hu1, hu2]
  · rw [if_neg hv]
    have hv_len : lenW2 (mulW2 v s1W2) = lenW2 v + lenW2 s1W2 := by
      have := lenW2_mul_s1 v; have hs1 : lenW2 s1W2 = 1 := rfl; omega
    rw [part1_len_add R q v s1W2 hv_len]
    ext u
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    split_ifs <;> ring

lemma heckeMul_basis_s0Inv (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1) (v : W2) :
    heckeEval (heckeMul q [(v, 1)] [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) =
      if lenW2 (mulW2 v s0W2) < lenW2 v then
        heckeEval [(mulW2 v s0W2, 1)]
      else
        heckeEval [(mulW2 v s0W2, qInv), (v, -(qInv * (q - 1)))] := by
  have hq' : qInv * q = 1 := by rw [mul_comm, hq]
  have hsplit : ([(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] : List (W2 × R)) =
      ([(s0W2, 1)] : List (W2 × R)).map (fun p => (p.1, qInv * p.2)) ++
      ([(piW2 0 0, 1)] : List (W2 × R)).map (fun p => (p.1, -(qInv * (q - 1)) * p.2)) := by
    simp
  have hlin : heckeEval (heckeMul q [(v, 1)] [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) =
      fun u => qInv * heckeEval (heckeMul q [(v, 1)] [(s0W2, 1)]) u +
        (-(qInv * (q - 1))) * heckeEval [(v, 1)] u := by
    ext u
    rw [hsplit, heckeMul_append_right, heckeMul_scale_right, heckeMul_scale_right, heckeMul_one_right]
  rw [hlin]
  by_cases hv : lenW2 (mulW2 v s0W2) < lenW2 v
  · rw [if_pos hv]
    have hv_len : lenW2 v = lenW2 (mulW2 v s0W2) + lenW2 s0W2 := by
      have := lenW2_mul_s0 v; have hs0 : lenW2 s0W2 = 1 := rfl; omega
    have hv_eq : heckeEval [(v, 1)] =
        heckeEval (heckeMul q [(mulW2 v s0W2, 1)] [(s0W2, 1)]) := by
      have hmul : mulW2 (mulW2 v s0W2) s0W2 = v := by rw [mulW2_assoc, s0W2_sq, mulW2_one_right]
      rw [part1_len_add R q (mulW2 v s0W2) s0W2 (by rw [hmul]; exact hv_len), hmul]
    have hmul_s0 : heckeEval (heckeMul q [(v, 1)] [(s0W2, 1)]) =
        heckeEval [(v, q - 1), (mulW2 v s0W2, q)] := by
      rw [heckeMul_congr_left q _ hv_eq, heckeMul_assoc,
        heckeMul_congr_right q _ (part1_concrete R q).2.1]
      have hsp : ([(s0W2, q - 1), (piW2 0 0, q)] : List (W2 × R)) =
          ([(s0W2, 1)] : List (W2 × R)).map (fun p => (p.1, (q - 1) * p.2)) ++
          ([(piW2 0 0, 1)] : List (W2 × R)).map (fun p => (p.1, q * p.2)) := by simp
      ext u
      rw [hsp, heckeMul_append_right, heckeMul_scale_right, heckeMul_scale_right,
        heckeMul_one_right, ← hv_eq]
      simp; try ring
    ext u
    rw [hmul_s0]
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    have hne : mulW2 v s0W2 ≠ v := by
      intro h; rw [h] at hv; omega
    by_cases hu1 : u = v
    · subst hu1; simp [Ne.symm hne]
    · by_cases hu2 : u = mulW2 v s0W2
      · subst hu2; simp [hu1, hq']
      · simp [hu1, hu2]
  · rw [if_neg hv]
    have hv_len : lenW2 (mulW2 v s0W2) = lenW2 v + lenW2 s0W2 := by
      have := lenW2_mul_s0 v; have hs0 : lenW2 s0W2 = 1 := rfl; omega
    rw [part1_len_add R q v s0W2 hv_len]
    ext u
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    split_ifs <;> ring

lemma heckeEval_mul_s1Inv (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1)
    (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q h [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) u =
      heckeEval h u * (if lenW2 (mulW2 u s1W2) < lenW2 u then 0 else -(qInv * (q - 1))) +
      heckeEval h (mulW2 u s1W2) * (if lenW2 u < lenW2 (mulW2 u s1W2) then 1 else qInv) := by
  induction h with
  | nil => simp [heckeEval_heckeMul]
  | cons wc t ih =>
    rcases wc with ⟨w, c⟩
    rw [heckeEval_heckeMul]
    simp only [List.map_cons, List.sum_cons]
    have ih' : (t.map (fun p => p.2 * heckeEval (heckeMulBasis q p.1 [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) u)).sum =
        heckeEval t u * (if lenW2 (mulW2 u s1W2) < lenW2 u then 0 else -(qInv * (q - 1))) +
        heckeEval t (mulW2 u s1W2) * (if lenW2 u < lenW2 (mulW2 u s1W2) then 1 else qInv) := by
      rw [← heckeEval_heckeMul]; exact ih
    rw [ih', ← heckeMul_singleton_left, heckeMul_basis_s1Inv R q qInv hq w]
    simp only [heckeEval_cons]
    have hne : mulW2 u s1W2 ≠ u := by
      intro heq; have := lenW2_mul_s1 u; rw [heq] at this; omega
    have huw : mulW2 (mulW2 u s1W2) s1W2 = u := by
      rw [mulW2_assoc, s1W2_sq, mulW2_one_right]
    by_cases hu1 : u = w
    · subst hu1
      by_cases hlt : lenW2 (mulW2 u s1W2) < lenW2 u
      · have hnot : ¬ lenW2 u < lenW2 (mulW2 u s1W2) := by omega
        simp [hlt, hnot, hne, Ne.symm hne]
      · have hlt2 : lenW2 u < lenW2 (mulW2 u s1W2) := by
          have := lenW2_mul_s1 u; omega
        simp [hlt, hlt2, hne, Ne.symm hne]; ring
    · by_cases hu2 : u = mulW2 w s1W2
      · have hwu : w = mulW2 u s1W2 := by rw [hu2, mulW2_assoc, s1W2_sq, mulW2_one_right]
        subst hwu
        have hlen := lenW2_mul_s1 u
        by_cases hlt : lenW2 (mulW2 u s1W2) < lenW2 u
        · have hnot : ¬ lenW2 u < lenW2 (mulW2 u s1W2) := by omega
          simp [hlt, hnot, huw, Ne.symm hne]; ring
        · have hlt2 : lenW2 u < lenW2 (mulW2 u s1W2) := by omega
          simp [hlt, hlt2, huw, Ne.symm hne]; ring
      · have hne2 : mulW2 u s1W2 ≠ w := by
          intro h; apply hu2; rw [← h, mulW2_assoc, s1W2_sq, mulW2_one_right]
        simp only [hne2, ↓reduceIte, zero_add]
        split_ifs <;> simp [hu1, hu2]

lemma heckeEval_mul_s0Inv (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1)
    (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q h [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) u =
      heckeEval h u * (if lenW2 (mulW2 u s0W2) < lenW2 u then 0 else -(qInv * (q - 1))) +
      heckeEval h (mulW2 u s0W2) * (if lenW2 u < lenW2 (mulW2 u s0W2) then 1 else qInv) := by
  induction h with
  | nil => simp [heckeEval_heckeMul]
  | cons wc t ih =>
    rcases wc with ⟨w, c⟩
    rw [heckeEval_heckeMul]
    simp only [List.map_cons, List.sum_cons]
    have ih' : (t.map (fun p => p.2 * heckeEval (heckeMulBasis q p.1 [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) u)).sum =
        heckeEval t u * (if lenW2 (mulW2 u s0W2) < lenW2 u then 0 else -(qInv * (q - 1))) +
        heckeEval t (mulW2 u s0W2) * (if lenW2 u < lenW2 (mulW2 u s0W2) then 1 else qInv) := by
      rw [← heckeEval_heckeMul]; exact ih
    rw [ih', ← heckeMul_singleton_left, heckeMul_basis_s0Inv R q qInv hq w]
    simp only [heckeEval_cons]
    have hne : mulW2 u s0W2 ≠ u := by
      intro heq; have := lenW2_mul_s0 u; rw [heq] at this; omega
    have huw : mulW2 (mulW2 u s0W2) s0W2 = u := by
      rw [mulW2_assoc, s0W2_sq, mulW2_one_right]
    by_cases hu1 : u = w
    · subst hu1
      by_cases hlt : lenW2 (mulW2 u s0W2) < lenW2 u
      · have hnot : ¬ lenW2 u < lenW2 (mulW2 u s0W2) := by omega
        simp [hlt, hnot, hne, Ne.symm hne]
      · have hlt2 : lenW2 u < lenW2 (mulW2 u s0W2) := by
          have := lenW2_mul_s0 u; omega
        simp [hlt, hlt2, hne, Ne.symm hne]; ring
    · by_cases hu2 : u = mulW2 w s0W2
      · have hwu : w = mulW2 u s0W2 := by rw [hu2, mulW2_assoc, s0W2_sq, mulW2_one_right]
        subst hwu
        have hlen := lenW2_mul_s0 u
        by_cases hlt : lenW2 (mulW2 u s0W2) < lenW2 u
        · have hnot : ¬ lenW2 u < lenW2 (mulW2 u s0W2) := by omega
          simp [hlt, hnot, huw, Ne.symm hne]; ring
        · have hlt2 : lenW2 u < lenW2 (mulW2 u s0W2) := by omega
          simp [hlt, hlt2, huw, Ne.symm hne]; ring
      · have hne2 : mulW2 u s0W2 ≠ w := by
          intro h; apply hu2; rw [← h, mulW2_assoc, s0W2_sq, mulW2_one_right]
        simp only [hne2, ↓reduceIte, zero_add]
        split_ifs <;> simp [hu1, hu2]

lemma part2_support_and_leading (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1) (w : W2) :
    (∀ u : W2, heckeEval (invBasis q qInv w) u ≠ 0 →
      lenW2 u ≤ lenW2 w ∧ detValW2 u = -detValW2 w) ∧
    heckeEval (invBasis q qInv w) (invW2 w) = qInv ^ lenW2 w := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    unfold invBasis
    split_ifs with h0 h1lt h0lt
    · refine ⟨?_, ?_⟩
      · intro u hu
        simp only [heckeEval_cons, heckeEval_nil, add_zero] at hu
        have huw : u = invW2 w := by
          by_contra hne; simp [hne] at hu
        subst huw
        rw [lenW2_inv, detValW2_inv]
        exact ⟨le_rfl, rfl⟩
      · simp [h0]
    · have ih' := ih _ h1lt _ rfl
      have hs1w_len : lenW2 (mulW2 s1W2 w) + 1 = lenW2 w := by
        have := lenW2_s1_mul w; omega
      have hdet_s1 : detValW2 s1W2 = 0 := rfl
      have hdet_w' : detValW2 (mulW2 s1W2 w) = detValW2 w := by
        rw [detValW2_mul, hdet_s1, zero_add]
      refine ⟨?_, ?_⟩
      · intro u hu
        rw [heckeEval_mul_s1Inv R q qInv hq] at hu
        by_cases hu0 : heckeEval (invBasis q qInv (mulW2 s1W2 w)) u = 0
        · have hu1 : heckeEval (invBasis q qInv (mulW2 s1W2 w)) (mulW2 u s1W2) ≠ 0 := by
            intro h; rw [hu0, h, zero_mul, zero_mul, add_zero] at hu; exact hu rfl
          have hsupp := ih'.1 (mulW2 u s1W2) hu1
          have hlen := lenW2_mul_s1 u
          have hdet_u : detValW2 (mulW2 u s1W2) = detValW2 u := by
            rw [detValW2_mul, hdet_s1, add_zero]
          exact ⟨by omega, by rw [← hdet_u, hsupp.2, hdet_w']⟩
        · have hsupp := ih'.1 u hu0
          exact ⟨by omega, by rw [hsupp.2, hdet_w']⟩
      · rw [heckeEval_mul_s1Inv R q qInv hq]
        have hlen_inv_w : lenW2 (invW2 w) = lenW2 w := lenW2_inv w
        have hmul_inv : mulW2 (invW2 w) s1W2 = invW2 (mulW2 s1W2 w) := by
          rw [invW2_mul]; rfl
        have hlen_inv_w' : lenW2 (mulW2 (invW2 w) s1W2) = lenW2 (mulW2 s1W2 w) := by
          rw [hmul_inv, lenW2_inv]
        have hu_zero : heckeEval (invBasis q qInv (mulW2 s1W2 w)) (invW2 w) = 0 := by
          by_contra hne
          have hle := (ih'.1 (invW2 w) hne).1
          omega
        have hnot : ¬ lenW2 (invW2 w) < lenW2 (mulW2 (invW2 w) s1W2) := by omega
        rw [hu_zero, zero_mul, zero_add, if_neg hnot, hmul_inv, ih'.2, ← hs1w_len, pow_succ]
    · have ih' := ih _ h0lt _ rfl
      have hs0w_len : lenW2 (mulW2 s0W2 w) + 1 = lenW2 w := by
        have := lenW2_s0_mul w; omega
      have hdet_s0 : detValW2 s0W2 = 0 := rfl
      have hdet_w' : detValW2 (mulW2 s0W2 w) = detValW2 w := by
        rw [detValW2_mul, hdet_s0, zero_add]
      refine ⟨?_, ?_⟩
      · intro u hu
        rw [heckeEval_mul_s0Inv R q qInv hq] at hu
        by_cases hu0 : heckeEval (invBasis q qInv (mulW2 s0W2 w)) u = 0
        · have hu1 : heckeEval (invBasis q qInv (mulW2 s0W2 w)) (mulW2 u s0W2) ≠ 0 := by
            intro h; rw [hu0, h, zero_mul, zero_mul, add_zero] at hu; exact hu rfl
          have hsupp := ih'.1 (mulW2 u s0W2) hu1
          have hlen := lenW2_mul_s0 u
          have hdet_u : detValW2 (mulW2 u s0W2) = detValW2 u := by
            rw [detValW2_mul, hdet_s0, add_zero]
          exact ⟨by omega, by rw [← hdet_u, hsupp.2, hdet_w']⟩
        · have hsupp := ih'.1 u hu0
          exact ⟨by omega, by rw [hsupp.2, hdet_w']⟩
      · rw [heckeEval_mul_s0Inv R q qInv hq]
        have hlen_inv_w : lenW2 (invW2 w) = lenW2 w := lenW2_inv w
        have hmul_inv : mulW2 (invW2 w) s0W2 = invW2 (mulW2 s0W2 w) := by
          rw [invW2_mul]; rfl
        have hlen_inv_w' : lenW2 (mulW2 (invW2 w) s0W2) = lenW2 (mulW2 s0W2 w) := by
          rw [hmul_inv, lenW2_inv]
        have hu_zero : heckeEval (invBasis q qInv (mulW2 s0W2 w)) (invW2 w) = 0 := by
          by_contra hne
          have hle := (ih'.1 (invW2 w) hne).1
          omega
        have hnot : ¬ lenW2 (invW2 w) < lenW2 (mulW2 (invW2 w) s0W2) := by omega
        rw [hu_zero, zero_mul, zero_add, if_neg hnot, hmul_inv, ih'.2, ← hs0w_len, pow_succ]
    · exfalso
      rcases lenW2_pos_descent w (Nat.pos_of_ne_zero h0) with h | h
      · exact h1lt h
      · exact h0lt h

lemma part3_dom_add (R : Type) [CommRing R] (q : R) (a1 b1 a2 b2 : Int)
    (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    heckeEval (heckeMul q [(piW2 a1 b1, 1)] [(piW2 a2 b2, 1)]) =
      heckeEval [(piW2 (a1 + a2) (b1 + b2), 1)] := by
  have hmul : mulW2 (piW2 a1 b1) (piW2 a2 b2) = piW2 (a1 + a2) (b1 + b2) := rfl
  have hlen : lenW2 (mulW2 (piW2 a1 b1) (piW2 a2 b2)) =
      lenW2 (piW2 a1 b1) + lenW2 (piW2 a2 b2) := by
    simp [lenW2, piW2, mulW2]; omega
  rw [part1_len_add R q (piW2 a1 b1) (piW2 a2 b2) hlen, hmul]

lemma heckeMul_inv_unique (R : Type) [CommRing R] (q : R) (a b c : List (W2 × R))
    (hab : heckeEval (heckeMul q a b) = heckeEval [(piW2 0 0, 1)])
    (hca : heckeEval (heckeMul q c a) = heckeEval [(piW2 0 0, 1)]) :
    heckeEval b = heckeEval c := by
  calc heckeEval b
      = heckeEval (heckeMul q [(piW2 0 0, 1)] b) := (heckeMul_one_left q b).symm
    _ = heckeEval (heckeMul q (heckeMul q c a) b) := (heckeMul_congr_left q b hca).symm
    _ = heckeEval (heckeMul q c (heckeMul q a b)) := heckeMul_assoc q c a b
    _ = heckeEval (heckeMul q c [(piW2 0 0, 1)]) := heckeMul_congr_right q c hab
    _ = heckeEval c := heckeMul_one_right q c

lemma heckeMul_comm_inv (R : Type) [CommRing R] (q : R) (x y yInv : List (W2 × R))
    (hcomm : heckeEval (heckeMul q x y) = heckeEval (heckeMul q y x))
    (hy1 : heckeEval (heckeMul q y yInv) = heckeEval [(piW2 0 0, 1)])
    (hy2 : heckeEval (heckeMul q yInv y) = heckeEval [(piW2 0 0, 1)]) :
    heckeEval (heckeMul q x yInv) = heckeEval (heckeMul q yInv x) := by
  calc heckeEval (heckeMul q x yInv)
      = heckeEval (heckeMul q [(piW2 0 0, 1)] (heckeMul q x yInv)) := (heckeMul_one_left q _).symm
    _ = heckeEval (heckeMul q (heckeMul q yInv y) (heckeMul q x yInv)) :=
        (heckeMul_congr_left q _ hy2).symm
    _ = heckeEval (heckeMul q yInv (heckeMul q y (heckeMul q x yInv))) := heckeMul_assoc q _ _ _
    _ = heckeEval (heckeMul q yInv (heckeMul q (heckeMul q y x) yInv)) :=
        heckeMul_congr_right q yInv (heckeMul_assoc q y x yInv).symm
    _ = heckeEval (heckeMul q yInv (heckeMul q (heckeMul q x y) yInv)) :=
        heckeMul_congr_right q yInv (heckeMul_congr_left q yInv hcomm.symm)
    _ = heckeEval (heckeMul q yInv (heckeMul q x (heckeMul q y yInv))) :=
        heckeMul_congr_right q yInv (heckeMul_assoc q x y yInv)
    _ = heckeEval (heckeMul q yInv (heckeMul q x [(piW2 0 0, 1)])) :=
        heckeMul_congr_right q yInv (heckeMul_congr_right q x hy1)
    _ = heckeEval (heckeMul q yInv x) :=
        heckeMul_congr_right q yInv (heckeMul_one_right q x)

lemma part3_well_def (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1)
    (a1 b1 c1 d1 a2 b2 c2 d2 : Int)
    (h1 : b1 ≤ a1) (h2 : d1 ≤ c1) (h3 : b2 ≤ a2) (h4 : d2 ≤ c2)
    (ha : a1 - c1 = a2 - c2) (hb : b1 - d1 = b2 - d2) :
    heckeEval (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1))) =
      heckeEval (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2))) := by
  have hY1 := part2_inv R q qInv hq (piW2 c1 d1)
  have hY2 := part2_inv R q qInv hq (piW2 c2 d2)
  have hX1Y1 : heckeEval (heckeMul q [(piW2 a1 b1, 1)] [(piW2 c1 d1, 1)]) =
      heckeEval (heckeMul q [(piW2 c1 d1, 1)] [(piW2 a1 b1, 1)]) := by
    rw [part3_dom_add R q a1 b1 c1 d1 h1 h2, part3_dom_add R q c1 d1 a1 b1 h2 h1,
      add_comm a1 c1, add_comm b1 d1]
  have hcomm1 := heckeMul_comm_inv R q [(piW2 a1 b1, 1)] [(piW2 c1 d1, 1)]
    (invBasis q qInv (piW2 c1 d1)) hX1Y1 hY1.1 hY1.2
  have hX1Y2 : heckeEval (heckeMul q [(piW2 a1 b1, 1)] [(piW2 c2 d2, 1)]) =
      heckeEval (heckeMul q [(piW2 c1 d1, 1)] [(piW2 a2 b2, 1)]) := by
    rw [part3_dom_add R q a1 b1 c2 d2 h1 h4, part3_dom_add R q c1 d1 a2 b2 h2 h3]
    have ha' : a1 + c2 = c1 + a2 := by omega
    have hb' : b1 + d2 = d1 + b2 := by omega
    rw [ha', hb']
  calc heckeEval (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))
      = heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 a1 b1, 1)]) := hcomm1
    _ = heckeEval (heckeMul q (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 a1 b1, 1)])
          [(piW2 0 0, 1)]) := (heckeMul_one_right q _).symm
    _ = heckeEval (heckeMul q (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 a1 b1, 1)])
          (heckeMul q [(piW2 c2 d2, 1)] (invBasis q qInv (piW2 c2 d2)))) :=
        (heckeMul_congr_right q _ hY2.1).symm
    _ = heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1))
          (heckeMul q [(piW2 a1 b1, 1)]
            (heckeMul q [(piW2 c2 d2, 1)] (invBasis q qInv (piW2 c2 d2))))) := heckeMul_assoc q _ _ _
    _ = heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1))
          (heckeMul q (heckeMul q [(piW2 a1 b1, 1)] [(piW2 c2 d2, 1)])
            (invBasis q qInv (piW2 c2 d2)))) :=
        heckeMul_congr_right q _ (heckeMul_assoc q _ _ _).symm
    _ = heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1))
          (heckeMul q (heckeMul q [(piW2 c1 d1, 1)] [(piW2 a2 b2, 1)])
            (invBasis q qInv (piW2 c2 d2)))) :=
        heckeMul_congr_right q _ (heckeMul_congr_left q _ hX1Y2)
    _ = heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1))
          (heckeMul q [(piW2 c1 d1, 1)]
            (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2))))) :=
        heckeMul_congr_right q _ (heckeMul_assoc q _ _ _)
    _ = heckeEval (heckeMul q (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 c1 d1, 1)])
          (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2)))) :=
        (heckeMul_assoc q _ _ _).symm
    _ = heckeEval (heckeMul q [(piW2 0 0, 1)]
          (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2)))) :=
        heckeMul_congr_left q _ hY1.2
    _ = heckeEval (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2))) :=
        heckeMul_one_left q _

lemma part3_hom (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1)
    (a1 b1 c1 d1 a2 b2 c2 d2 : Int)
    (h1 : b1 ≤ a1) (h2 : d1 ≤ c1) (h3 : b2 ≤ a2) (h4 : d2 ≤ c2) :
    heckeEval
      (heckeMul q
        (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))
        (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2)))) =
      heckeEval
        (heckeMul q [(piW2 (a1 + a2) (b1 + b2), 1)]
          (invBasis q qInv (piW2 (c1 + c2) (d1 + d2)))) := by
  have hY1 := part2_inv R q qInv hq (piW2 c1 d1)
  have hY2 := part2_inv R q qInv hq (piW2 c2 d2)
  have hY12 := part2_inv R q qInv hq (piW2 (c1 + c2) (d1 + d2))
  have hX2Y1 : heckeEval (heckeMul q [(piW2 a2 b2, 1)] [(piW2 c1 d1, 1)]) =
      heckeEval (heckeMul q [(piW2 c1 d1, 1)] [(piW2 a2 b2, 1)]) := by
    rw [part3_dom_add R q a2 b2 c1 d1 h3 h2, part3_dom_add R q c1 d1 a2 b2 h2 h3,
      add_comm a2 c1, add_comm b2 d1]
  have hcomm := heckeMul_comm_inv R q [(piW2 a2 b2, 1)] [(piW2 c1 d1, 1)]
    (invBasis q qInv (piW2 c1 d1)) hX2Y1 hY1.1 hY1.2
  have hY_prod : heckeEval (heckeMul q [(piW2 c2 d2, 1)] [(piW2 c1 d1, 1)]) =
      heckeEval [(piW2 (c1 + c2) (d1 + d2), 1)] := by
    rw [part3_dom_add R q c2 d2 c1 d1 h4 h2, add_comm c2 c1, add_comm d2 d1]
  have hinv_prod : heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1))
      (invBasis q qInv (piW2 c2 d2))) =
      heckeEval (invBasis q qInv (piW2 (c1 + c2) (d1 + d2))) := by
    symm
    apply heckeMul_inv_unique R q [(piW2 (c1 + c2) (d1 + d2), 1)] _ _ hY12.1
    calc heckeEval (heckeMul q (heckeMul q (invBasis q qInv (piW2 c1 d1))
            (invBasis q qInv (piW2 c2 d2))) [(piW2 (c1 + c2) (d1 + d2), 1)])
        = heckeEval (heckeMul q (heckeMul q (invBasis q qInv (piW2 c1 d1))
            (invBasis q qInv (piW2 c2 d2)))
            (heckeMul q [(piW2 c2 d2, 1)] [(piW2 c1 d1, 1)])) :=
          heckeMul_congr_right q _ hY_prod.symm
      _ = heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1))
            (heckeMul q (invBasis q qInv (piW2 c2 d2))
              (heckeMul q [(piW2 c2 d2, 1)] [(piW2 c1 d1, 1)]))) := heckeMul_assoc q _ _ _
      _ = heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1))
            (heckeMul q (heckeMul q (invBasis q qInv (piW2 c2 d2)) [(piW2 c2 d2, 1)])
              [(piW2 c1 d1, 1)])) := heckeMul_congr_right q _ (heckeMul_assoc q _ _ _).symm
      _ = heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1))
            (heckeMul q [(piW2 0 0, 1)] [(piW2 c1 d1, 1)])) :=
          heckeMul_congr_right q _ (heckeMul_congr_left q _ hY2.2)
      _ = heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 c1 d1, 1)]) :=
          heckeMul_congr_right q _ (heckeMul_one_left q _)
      _ = heckeEval [(piW2 0 0, 1)] := hY1.2
  calc heckeEval (heckeMul q
          (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))
          (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2))))
      = heckeEval (heckeMul q [(piW2 a1 b1, 1)]
          (heckeMul q (invBasis q qInv (piW2 c1 d1))
            (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2))))) :=
        heckeMul_assoc q _ _ _
    _ = heckeEval (heckeMul q [(piW2 a1 b1, 1)]
          (heckeMul q (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 a2 b2, 1)])
            (invBasis q qInv (piW2 c2 d2)))) :=
        heckeMul_congr_right q _ (heckeMul_assoc q _ _ _).symm
    _ = heckeEval (heckeMul q [(piW2 a1 b1, 1)]
          (heckeMul q (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c1 d1)))
            (invBasis q qInv (piW2 c2 d2)))) :=
        heckeMul_congr_right q _ (heckeMul_congr_left q _ hcomm.symm)
    _ = heckeEval (heckeMul q [(piW2 a1 b1, 1)]
          (heckeMul q [(piW2 a2 b2, 1)]
            (heckeMul q (invBasis q qInv (piW2 c1 d1)) (invBasis q qInv (piW2 c2 d2))))) :=
        heckeMul_congr_right q _ (heckeMul_assoc q _ _ _)
    _ = heckeEval (heckeMul q (heckeMul q [(piW2 a1 b1, 1)] [(piW2 a2 b2, 1)])
          (heckeMul q (invBasis q qInv (piW2 c1 d1)) (invBasis q qInv (piW2 c2 d2)))) :=
        (heckeMul_assoc q _ _ _).symm
    _ = heckeEval (heckeMul q [(piW2 (a1 + a2) (b1 + b2), 1)]
          (invBasis q qInv (piW2 (c1 + c2) (d1 + d2)))) := by
        rw [heckeMul_congr_left q _ (part3_dom_add R q a1 b1 a2 b2 h1 h3),
          heckeMul_congr_right q _ hinv_prod]

lemma part4_all (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1) :
    (heckeEval (invBasis q qInv (piW2 1 0)) =
      heckeEval [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))]) ∧
    (heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))]) =
      heckeEval [(piW2 0 0, 1)]) ∧
    (∀ (c : R),
      heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) s1W2 =
        1 - qInv) ∧
    (q ≠ 1 → ∀ (c : R),
      heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) ≠
        heckeEval [(piW2 0 0, 1)]) := by
  have hq' : qInv * q = 1 := by rw [mul_comm, hq]
  have h1 : heckeEval (invBasis q qInv (piW2 1 0)) =
      heckeEval [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))] := by
    have hstep : invBasis q qInv (piW2 1 0) =
        heckeMul q (invBasis q qInv omW2) [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] := by
      have hm : mulW2 s1W2 (piW2 1 0) = omW2 := rfl
      have hl1 : lenW2 (piW2 1 0) = 1 := rfl
      have hl0 : lenW2 omW2 = 0 := rfl
      rw [invBasis]
      simp [hl1, hm, hl0]
    have hbase : invBasis q qInv omW2 = [(omInvW2, (1 : R))] := by
      have hl0 : lenW2 omW2 = 0 := rfl
      have hi : invW2 omW2 = omInvW2 := rfl
      rw [invBasis]
      simp [hl0, hi]
    rw [hstep, hbase, heckeMul_singleton_left]
    have hbm : heckeMulBasis q omInvW2 [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] =
        [(piW2 (-1) 0, qInv), (omInvW2, -(qInv * (q - 1)))] := by
      have hl0 : lenW2 omInvW2 = 0 := rfl
      rw [heckeMulBasis]
      simp [hl0]
      exact ⟨rfl, rfl⟩
    rw [hbm]
    ext u
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    have hcoeff : -(qInv * (q - 1)) = -(1 - qInv) := by
      calc -(qInv * (q - 1)) = -(qInv * q - qInv) := by ring
        _ = -(1 - qInv) := by rw [hq']
    rw [hcoeff]
  have h2 : heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))]) =
      heckeEval [(piW2 0 0, 1)] := by
    rw [← heckeMul_congr_right q [(piW2 1 0, 1)] h1]
    exact (part2_inv R q qInv hq (piW2 1 0)).1
  have h3 : ∀ (c : R),
      heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) s1W2 =
        1 - qInv := by
    intro c
    rw [heckeMul_singleton_left]
    have hstep : heckeMulBasis q (piW2 1 0) [(piW2 (-1) 0, qInv), (s1W2, -c)] =
        heckeMulS1 q (heckeMulBasis q omW2 [(piW2 (-1) 0, qInv), (s1W2, -c)]) := by
      have hm : mulW2 s1W2 (piW2 1 0) = omW2 := rfl
      have hl1 : lenW2 (piW2 1 0) = 1 := rfl
      have hl0 : lenW2 omW2 = 0 := rfl
      rw [heckeMulBasis]
      simp [hl1, hm, hl0]
    have hbase : heckeMulBasis q omW2 [(piW2 (-1) 0, qInv), (s1W2, -c)] =
        [(s1W2, qInv), (mulW2 omW2 s1W2, -c)] := by
      have hl0 : lenW2 omW2 = 0 := rfl
      rw [heckeMulBasis]
      simp [hl0]
      rfl
    rw [hstep, hbase, heckeEval_heckeMulS1]
    have hl_s1 : lenW2 s1W2 = 1 := rfl
    have hl_sq : lenW2 (mulW2 s1W2 s1W2) = 0 := rfl
    rw [if_pos (by omega)]
    have hne1 : s1W2 ≠ mulW2 omW2 s1W2 := by decide
    have hne2 : mulW2 s1W2 s1W2 ≠ s1W2 := by decide
    have hne3 : mulW2 s1W2 s1W2 ≠ mulW2 omW2 s1W2 := by decide
    simp only [heckeEval_cons, heckeEval_nil, ↓reduceIte, if_neg hne1, if_neg hne2, if_neg hne3,
      add_zero]
    calc qInv * (q - 1) = qInv * q - qInv := by ring
      _ = 1 - qInv := by rw [hq']
  refine ⟨h1, h2, h3, ?_⟩
  intro hqne c heq
  have hval := congrFun heq s1W2
  rw [h3 c] at hval
  have hrhs : heckeEval ([(piW2 0 0, (1 : R))] : List (W2 × R)) s1W2 = 0 := by
    simp [piW2, s1W2, heckeEval]
  rw [hrhs] at hval
  have hqi : qInv = 1 := by
    calc qInv = 1 - (1 - qInv) := by ring
      _ = 1 - 0 := by rw [hval]
      _ = 1 := by ring
  apply hqne
  calc q = q * 1 := (mul_one q).symm
    _ = q * qInv := by rw [hqi]
    _ = 1 := hq

lemma list_ofFn_sum_add : ∀ (n : Nat) (f g : Fin n → Int),
    (List.ofFn (fun i => f i + g i)).sum = (List.ofFn f).sum + (List.ofFn g).sum
  | 0, _, _ => by simp
  | n + 1, f, g => by
    simp only [List.ofFn_succ, List.sum_cons, list_ofFn_sum_add n]
    omega

lemma domLenSum_add : ∀ (n : Nat) (lam mu : Fin n → Int),
    domLenSum n (fun i => lam i + mu i) = domLenSum n lam + domLenSum n mu
  | 0, _, _ => rfl
  | n + 1, lam, mu => by
    simp only [domLenSum, domLenSum_add n]
    have hfun : (fun i : Fin n => lam 0 + mu 0 - (lam i.succ + mu i.succ)) =
        (fun i : Fin n => (lam 0 - lam i.succ) + (mu 0 - mu i.succ)) := by
      ext i; omega
    rw [hfun, list_ofFn_sum_add]
    omega

lemma foldl_mul_init {A : Type} [Ring A] (f : Nat → A) (l : List Nat) (a : A) :
    l.foldl (fun acc i => acc * f i) a = a * l.foldl (fun acc i => acc * f i) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * f x), ih (f x), mul_assoc]

lemma pow_mul_invPow {A : Type} [Ring A] (x y : A) (h1 : x * y = 1) (h2 : y * x = 1) (m : Nat) :
    x ^ m * y ^ m = 1 ∧ y ^ m * x ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    constructor
    · calc x ^ (m + 1) * y ^ (m + 1)
          = (x ^ m * x) * (y * y ^ m) := by rw [pow_succ, pow_succ']
        _ = x ^ m * (x * y) * y ^ m := by simp only [mul_assoc]
        _ = x ^ m * y ^ m := by rw [h1, mul_one]
        _ = 1 := ih.1
    · calc y ^ (m + 1) * x ^ (m + 1)
          = (y ^ m * y) * (x * x ^ m) := by rw [pow_succ, pow_succ']
        _ = y ^ m * (y * x) * x ^ m := by simp only [mul_assoc]
        _ = y ^ m * x ^ m := by rw [h2, mul_one]
        _ = 1 := ih.2

lemma part5_word_inv (A : Type) [Ring A] (q qInv : A) (gen : Nat → A) (om omInv : A)
    (hq_comm : ∀ x : A, q * x = x * q)
    (hqInv_comm : ∀ x : A, qInv * x = x * qInv)
    (hq : q * qInv = 1)
    (hom1 : om * omInv = 1)
    (hom2 : omInv * om = 1)
    (hgen : ∀ i : Nat, gen i * gen i = (q - 1) * gen i + q)
    (word : List Nat) (k : Int) :
    heckeWordProd gen om omInv word k * heckeWordInv q qInv gen om omInv word k = 1 ∧
    heckeWordInv q qInv gen om omInv word k * heckeWordProd gen om omInv word k = 1 := by
  let genInv : Nat → A := fun i => qInv * (gen i - (q - 1))
  have hq' : qInv * q = 1 := by rw [hqInv_comm q, hq]
  have hgen_inv : ∀ i : Nat, gen i * genInv i = 1 ∧ genInv i * gen i = 1 := by
    intro i
    have hq_sub : gen i * (q - 1) = (q - 1) * gen i := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hq_comm (gen i)]
    constructor
    · calc gen i * (qInv * (gen i - (q - 1)))
          = (gen i * qInv) * (gen i - (q - 1)) := by rw [mul_assoc]
        _ = (qInv * gen i) * (gen i - (q - 1)) := by rw [hqInv_comm]
        _ = qInv * (gen i * gen i - gen i * (q - 1)) := by rw [mul_assoc, mul_sub]
        _ = qInv * (((q - 1) * gen i + q) - (q - 1) * gen i) := by rw [hgen i, hq_sub]
        _ = qInv * q := by rw [add_sub_cancel_left]
        _ = 1 := hq'
    · calc (qInv * (gen i - (q - 1))) * gen i
          = qInv * ((gen i - (q - 1)) * gen i) := by rw [mul_assoc]
        _ = qInv * (gen i * gen i - (q - 1) * gen i) := by rw [sub_mul]
        _ = qInv * (((q - 1) * gen i + q) - (q - 1) * gen i) := by rw [hgen i]
        _ = qInv * q := by rw [add_sub_cancel_left]
        _ = 1 := hq'
  have hword_inv : ∀ w : List Nat,
      w.foldl (fun acc i => acc * gen i) 1 * w.reverse.foldl (fun acc i => acc * genInv i) 1 = 1 ∧
      w.reverse.foldl (fun acc i => acc * genInv i) 1 * w.foldl (fun acc i => acc * gen i) 1 = 1 := by
    intro w
    induction w with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil, one_mul]
      rw [foldl_mul_init gen xs (gen x)]
      have h1 := hgen_inv x
      constructor
      · calc (gen x * xs.foldl (fun acc i => acc * gen i) 1) *
              (xs.reverse.foldl (fun acc i => acc * genInv i) 1 * genInv x)
            = gen x * (xs.foldl (fun acc i => acc * gen i) 1 *
                xs.reverse.foldl (fun acc i => acc * genInv i) 1) * genInv x := by
              simp only [mul_assoc]
          _ = gen x * 1 * genInv x := by rw [ih.1]
          _ = gen x * genInv x := by rw [mul_one]
          _ = 1 := h1.1
      · calc (xs.reverse.foldl (fun acc i => acc * genInv i) 1 * genInv x) *
              (gen x * xs.foldl (fun acc i => acc * gen i) 1)
            = xs.reverse.foldl (fun acc i => acc * genInv i) 1 *
                (genInv x * gen x) * xs.foldl (fun acc i => acc * gen i) 1 := by
              simp only [mul_assoc]
          _ = xs.reverse.foldl (fun acc i => acc * genInv i) 1 * 1 *
                xs.foldl (fun acc i => acc * gen i) 1 := by rw [h1.2]
          _ = xs.reverse.foldl (fun acc i => acc * genInv i) 1 *
                xs.foldl (fun acc i => acc * gen i) 1 := by rw [mul_one]
          _ = 1 := ih.2
  have hw := hword_inv word
  unfold heckeWordProd heckeWordInv
  change (let prodS := word.foldl (fun acc i => acc * gen i) 1;
      match k with
      | Int.ofNat m => prodS * om ^ m
      | Int.negSucc m => prodS * omInv ^ (m + 1)) *
      word.reverse.foldl (fun acc i => acc * genInv i) (match k with
      | Int.ofNat m => omInv ^ m
      | Int.negSucc m => om ^ (m + 1)) = 1 ∧
      word.reverse.foldl (fun acc i => acc * genInv i) (match k with
      | Int.ofNat m => omInv ^ m
      | Int.negSucc m => om ^ (m + 1)) *
      (let prodS := word.foldl (fun acc i => acc * gen i) 1;
      match k with
      | Int.ofNat m => prodS * om ^ m
      | Int.negSucc m => prodS * omInv ^ (m + 1)) = 1
  rw [foldl_mul_init genInv word.reverse]
  cases k with
  | ofNat m =>
    have hpow := pow_mul_invPow om omInv hom1 hom2 m
    constructor
    · calc (word.foldl (fun acc i => acc * gen i) 1 * om ^ m) *
            (omInv ^ m * word.reverse.foldl (fun acc i => acc * genInv i) 1)
          = word.foldl (fun acc i => acc * gen i) 1 * (om ^ m * omInv ^ m) *
              word.reverse.foldl (fun acc i => acc * genInv i) 1 := by
            simp only [mul_assoc]
        _ = word.foldl (fun acc i => acc * gen i) 1 *
              word.reverse.foldl (fun acc i => acc * genInv i) 1 := by rw [hpow.1, mul_one]
        _ = 1 := hw.1
    · calc (omInv ^ m * word.reverse.foldl (fun acc i => acc * genInv i) 1) *
            (word.foldl (fun acc i => acc * gen i) 1 * om ^ m)
          = omInv ^ m * (word.reverse.foldl (fun acc i => acc * genInv i) 1 *
              word.foldl (fun acc i => acc * gen i) 1) * om ^ m := by
            simp only [mul_assoc]
        _ = omInv ^ m * om ^ m := by rw [hw.2, mul_one]
        _ = 1 := hpow.2
  | negSucc m =>
    have hpow := pow_mul_invPow omInv om hom2 hom1 (m + 1)
    constructor
    · calc (word.foldl (fun acc i => acc * gen i) 1 * omInv ^ (m + 1)) *
            (om ^ (m + 1) * word.reverse.foldl (fun acc i => acc * genInv i) 1)
          = word.foldl (fun acc i => acc * gen i) 1 * (omInv ^ (m + 1) * om ^ (m + 1)) *
              word.reverse.foldl (fun acc i => acc * genInv i) 1 := by
            simp only [mul_assoc]
        _ = word.foldl (fun acc i => acc * gen i) 1 *
              word.reverse.foldl (fun acc i => acc * genInv i) 1 := by rw [hpow.1, mul_one]
        _ = 1 := hw.1
    · calc (om ^ (m + 1) * word.reverse.foldl (fun acc i => acc * genInv i) 1) *
            (word.foldl (fun acc i => acc * gen i) 1 * omInv ^ (m + 1))
          = om ^ (m + 1) * (word.reverse.foldl (fun acc i => acc * genInv i) 1 *
              word.foldl (fun acc i => acc * gen i) 1) * omInv ^ (m + 1) := by
            simp only [mul_assoc]
        _ = om ^ (m + 1) * omInv ^ (m + 1) := by rw [hw.2, mul_one]
        _ = 1 := hpow.2

end MainParts

end OMA.P_mo_425757

theorem OMA.solution : type_of% @OMA.S_mo_425757.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ q
    have hc := OMA.P_mo_425757.part1_concrete R q
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, OMA.P_mo_425757.part1_len_add R q⟩
  · intro R _ q qInv hq
    refine ⟨OMA.P_mo_425757.part2_inv R q qInv hq, ?_, ?_⟩
    · intro w u hu
      exact (OMA.P_mo_425757.part2_support_and_leading R q qInv hq w).1 u hu
    · intro w
      exact (OMA.P_mo_425757.part2_support_and_leading R q qInv hq w).2
  · intro R _ q qInv hq
    exact ⟨OMA.P_mo_425757.part3_dom_add R q,
      OMA.P_mo_425757.part3_well_def R q qInv hq,
      OMA.P_mo_425757.part3_hom R q qInv hq⟩
  · intro R _ q qInv hq
    exact OMA.P_mo_425757.part4_all R q qInv hq
  · exact ⟨OMA.P_mo_425757.domLenSum_add, OMA.P_mo_425757.part5_word_inv⟩
