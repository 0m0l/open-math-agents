import OMAStatements.S_mo_414330

open OMA.S_mo_414330

namespace OMA.P_mo_414330

variable {V : Type}

lemma h2 : (2 : ZMod 2) = 0 := by decide

lemma z2 (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

lemma cup_nil (i : ℕ) (a b : Cochain V) : cup i a b [] = 0 := by
  cases i <;> rfl

lemma cup_zero_cons (a b : Cochain V) (j : V) (τ : List V) :
    cup 0 a b (j :: τ) = cup 0 (fun s => a (j :: s)) b τ + b (j :: τ) * a [j] := rfl

lemma cup_succ_cons (i : ℕ) (a b : Cochain V) (j : V) (τ : List V) :
    cup (i + 1) a b (j :: τ) = cup (i + 1) (fun s => a (j :: s)) b τ +
      cup i (fun s => b (j :: s)) (fun s => a (j :: s)) τ := rfl

lemma cobdry_nil (c : Cochain V) : cobdry c [] = 0 := by
  show (∑ i : Fin 0, c (([] : List V).eraseIdx i)) = 0
  exact Fin.sum_univ_zero _

lemma cobdry_cons (c : Cochain V) (j : V) (τ : List V) :
    cobdry c (j :: τ) = c τ + cobdry (fun s => c (j :: s)) τ := by
  show (∑ i : Fin (τ.length + 1), c ((j :: τ).eraseIdx i)) =
    c τ + ∑ i : Fin τ.length, c (j :: τ.eraseIdx i)
  rw [Fin.sum_univ_succ]
  simp [List.eraseIdx_cons_succ]

lemma cobdry_add (c d : Cochain V) : cobdry (c + d) = cobdry c + cobdry d := by
  funext σ
  simp only [cobdry, Pi.add_apply, Finset.sum_add_distrib]

lemma cobdry_mul_const (c : Cochain V) (k : ZMod 2) :
    cobdry (fun σ => c σ * k) = fun σ => cobdry c σ * k := by
  funext σ
  simp only [cobdry, Finset.sum_mul]

lemma cobdry_shift (c : Cochain V) (j : V) :
    (fun s => cobdry c (j :: s)) = c + cobdry (fun s => c (j :: s)) := by
  funext s
  rw [cobdry_cons]
  rfl

lemma cobdry_cobdry_apply (c : Cochain V) (σ : List V) : cobdry (cobdry c) σ = 0 := by
  induction σ generalizing c with
  | nil => exact cobdry_nil _
  | cons j τ ih =>
    rw [cobdry_cons, cobdry_shift, cobdry_add, Pi.add_apply, ih, add_zero]
    exact z2 _

lemma cobdry_cobdry (c : Cochain V) : cobdry (cobdry c) = 0 :=
  funext (cobdry_cobdry_apply c)

/-- Bilinearity of the cup-`i` products. -/
lemma cup_add (σ : List V) : ∀ i : ℕ,
    (∀ a a' b : Cochain V, cup i (a + a') b σ = cup i a b σ + cup i a' b σ) ∧
    (∀ a b b' : Cochain V, cup i a (b + b') σ = cup i a b σ + cup i a b' σ) := by
  induction σ with
  | nil =>
    intro i
    refine ⟨fun a a' b => ?_, fun a b b' => ?_⟩
    · rw [cup_nil, cup_nil, cup_nil, add_zero]
    · rw [cup_nil, cup_nil, cup_nil, add_zero]
  | cons j τ ih =>
    intro i
    cases i with
    | zero =>
      refine ⟨fun a a' b => ?_, fun a b b' => ?_⟩
      · have h := (ih 0).1 (fun s => a (j :: s)) (fun s => a' (j :: s)) b
        rw [cup_zero_cons, cup_zero_cons, cup_zero_cons]
        have e : (fun s => (a + a') (j :: s)) = (fun s => a (j :: s)) + (fun s => a' (j :: s)) :=
          rfl
        rw [e, h, Pi.add_apply]
        ring
      · have h := (ih 0).2 (fun s => a (j :: s)) b b'
        rw [cup_zero_cons, cup_zero_cons, cup_zero_cons, h, Pi.add_apply]
        ring
    | succ i =>
      refine ⟨fun a a' b => ?_, fun a b b' => ?_⟩
      · have h := (ih (i + 1)).1 (fun s => a (j :: s)) (fun s => a' (j :: s)) b
        have h' := (ih i).2 (fun s => b (j :: s)) (fun s => a (j :: s)) (fun s => a' (j :: s))
        rw [cup_succ_cons, cup_succ_cons, cup_succ_cons]
        have e : (fun s => (a + a') (j :: s)) = (fun s => a (j :: s)) + (fun s => a' (j :: s)) :=
          rfl
        rw [e, h, h']
        ring
      · have h := (ih (i + 1)).2 (fun s => a (j :: s)) b b'
        have h' := (ih i).1 (fun s => b (j :: s)) (fun s => b' (j :: s)) (fun s => a (j :: s))
        rw [cup_succ_cons, cup_succ_cons, cup_succ_cons]
        have e : (fun s => (b + b') (j :: s)) = (fun s => b (j :: s)) + (fun s => b' (j :: s)) :=
          rfl
        rw [e, h, h']
        ring

lemma cup_zero_right (i : ℕ) (a : Cochain V) (σ : List V) : cup i a 0 σ = 0 := by
  have h := (cup_add σ i).2 a 0 0
  rw [add_zero] at h
  linear_combination -h

/-- Steenrod's coboundary formula, with the `∪₋₁` terms `a σ * b []` written out. -/
lemma cob_formula (σ : List V) :
    (∀ a b : Cochain V, cobdry (cup 0 a b) σ =
      cup 0 (cobdry a) b σ + cup 0 a (cobdry b) σ + (a σ * b [] + b σ * a [])) ∧
    (∀ (i : ℕ) (a b : Cochain V), cobdry (cup (i + 1) a b) σ =
      cup (i + 1) (cobdry a) b σ + cup (i + 1) a (cobdry b) σ + cup i a b σ + cup i b a σ) := by
  induction σ with
  | nil =>
    refine ⟨fun a b => ?_, fun i a b => ?_⟩
    · rw [cobdry_nil, cup_nil, cup_nil]
      linear_combination (-(a [] * b [])) * h2
    · rw [cobdry_nil, cup_nil, cup_nil, cup_nil, cup_nil]
      ring
  | cons j τ ih =>
    obtain ⟨ih0, ihs⟩ := ih
    refine ⟨fun a b => ?_, fun i a b => ?_⟩
    · have e1 : cobdry (cup 0 a b) (j :: τ) = cup 0 a b τ +
          (cobdry (cup 0 (fun s => a (j :: s)) b) τ + cobdry (fun s => b (j :: s)) τ * a [j]) := by
        rw [cobdry_cons]
        have e : (fun s => cup 0 a b (j :: s)) =
            cup 0 (fun s => a (j :: s)) b + (fun s => (fun s => b (j :: s)) s * a [j]) := by
          funext s
          rfl
        rw [e, cobdry_add, cobdry_mul_const]
        rfl
      have e2 : cobdry (cup 0 (fun s => a (j :: s)) b) τ =
          cup 0 (cobdry (fun s => a (j :: s))) b τ + cup 0 (fun s => a (j :: s)) (cobdry b) τ +
            (a (j :: τ) * b [] + b τ * a [j]) := ih0 _ _
      have e3 : cup 0 (cobdry a) b (j :: τ) =
          cup 0 a b τ + cup 0 (cobdry (fun s => a (j :: s))) b τ + b (j :: τ) * a [] := by
        rw [cup_zero_cons, cobdry_shift, (cup_add τ 0).1, cobdry_cons, cobdry_nil, add_zero]
      have e4 : cup 0 a (cobdry b) (j :: τ) = cup 0 (fun s => a (j :: s)) (cobdry b) τ +
          (b τ + cobdry (fun s => b (j :: s)) τ) * a [j] := by
        rw [cup_zero_cons, cobdry_cons]
      linear_combination e1 + e2 - e3 - e4 + (-(b (j :: τ) * a [])) * h2
    · have f1 : cobdry (cup (i + 1) a b) (j :: τ) = cup (i + 1) a b τ +
          (cobdry (cup (i + 1) (fun s => a (j :: s)) b) τ +
            cobdry (cup i (fun s => b (j :: s)) (fun s => a (j :: s))) τ) := by
        rw [cobdry_cons]
        have e : (fun s => cup (i + 1) a b (j :: s)) =
            cup (i + 1) (fun s => a (j :: s)) b +
              cup i (fun s => b (j :: s)) (fun s => a (j :: s)) := by
          funext s
          rfl
        rw [e, cobdry_add]
        rfl
      have f2 : cobdry (cup (i + 1) (fun s => a (j :: s)) b) τ =
          cup (i + 1) (cobdry (fun s => a (j :: s))) b τ +
            cup (i + 1) (fun s => a (j :: s)) (cobdry b) τ +
            cup i (fun s => a (j :: s)) b τ + cup i b (fun s => a (j :: s)) τ := ihs i _ _
      have f4 : cup (i + 1) (cobdry a) b (j :: τ) =
          cup (i + 1) a b τ + cup (i + 1) (cobdry (fun s => a (j :: s))) b τ +
            (cup i (fun s => b (j :: s)) a τ +
              cup i (fun s => b (j :: s)) (cobdry (fun s => a (j :: s))) τ) := by
        rw [cup_succ_cons, cobdry_shift, (cup_add τ (i + 1)).1, (cup_add τ i).2]
      have f5 : cup (i + 1) a (cobdry b) (j :: τ) =
          cup (i + 1) (fun s => a (j :: s)) (cobdry b) τ +
            (cup i b (fun s => a (j :: s)) τ +
              cup i (cobdry (fun s => b (j :: s))) (fun s => a (j :: s)) τ) := by
        rw [cup_succ_cons, cobdry_shift, (cup_add τ i).1]
      cases i with
      | zero =>
        have f3 : cobdry (cup 0 (fun s => b (j :: s)) (fun s => a (j :: s))) τ =
            cup 0 (cobdry (fun s => b (j :: s))) (fun s => a (j :: s)) τ +
              cup 0 (fun s => b (j :: s)) (cobdry (fun s => a (j :: s))) τ +
              (b (j :: τ) * a [j] + a (j :: τ) * b [j]) := ih0 _ _
        have f6 : cup 0 a b (j :: τ) = cup 0 (fun s => a (j :: s)) b τ + b (j :: τ) * a [j] := rfl
        have f7 : cup 0 b a (j :: τ) = cup 0 (fun s => b (j :: s)) a τ + a (j :: τ) * b [j] := rfl
        linear_combination f1 + f2 + f3 - f4 - f5 - f6 - f7 +
          (-(cup 0 (fun s => b (j :: s)) a τ)) * h2
      | succ i' =>
        have f3 : cobdry (cup (i' + 1) (fun s => b (j :: s)) (fun s => a (j :: s))) τ =
            cup (i' + 1) (cobdry (fun s => b (j :: s))) (fun s => a (j :: s)) τ +
              cup (i' + 1) (fun s => b (j :: s)) (cobdry (fun s => a (j :: s))) τ +
              cup i' (fun s => b (j :: s)) (fun s => a (j :: s)) τ +
              cup i' (fun s => a (j :: s)) (fun s => b (j :: s)) τ := ihs i' _ _
        have f6 : cup (i' + 1) a b (j :: τ) = cup (i' + 1) (fun s => a (j :: s)) b τ +
            cup i' (fun s => b (j :: s)) (fun s => a (j :: s)) τ := rfl
        have f7 : cup (i' + 1) b a (j :: τ) = cup (i' + 1) (fun s => b (j :: s)) a τ +
            cup i' (fun s => a (j :: s)) (fun s => b (j :: s)) τ := rfl
        linear_combination f1 + f2 + f3 - f4 - f5 - f6 - f7 +
          (-(cup (i' + 1) (fun s => b (j :: s)) a τ)) * h2

lemma cup0_formula (a b : Cochain V) (σ : List V) :
    cup 0 a b σ = ∑ p : Fin σ.length, a (σ.take (p + 1)) * b (σ.drop p) := by
  induction σ generalizing a with
  | nil =>
    rw [cup_nil]
    exact (Fin.sum_univ_zero _).symm
  | cons j τ ih =>
    rw [cup_zero_cons, ih]
    show _ = ∑ p : Fin (τ.length + 1), a ((j :: τ).take (p + 1)) * b ((j :: τ).drop p)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, List.take_succ_cons, List.take_zero,
      List.drop_zero, List.drop_succ_cons]
    ring

lemma cup_supp (σ : List V) : ∀ (i : ℕ) (a b : Cochain V), cup i a b σ ≠ 0 →
    ∃ τ₁ τ₂ : List V, a τ₁ ≠ 0 ∧ b τ₂ ≠ 0 ∧ τ₁.length + τ₂.length = σ.length + i + 1 := by
  induction σ with
  | nil =>
    intro i a b h
    exact absurd (cup_nil i a b) h
  | cons j τ ih =>
    intro i a b h
    cases i with
    | zero =>
      rw [cup_zero_cons] at h
      by_cases h1 : cup 0 (fun s => a (j :: s)) b τ = 0
      · rw [h1, zero_add] at h
        refine ⟨[j], j :: τ, right_ne_zero_of_mul h, left_ne_zero_of_mul h, ?_⟩
        simp only [List.length_cons, List.length_nil]
        omega
      · obtain ⟨τ₁, τ₂, ha, hb, hl⟩ := ih 0 _ _ h1
        refine ⟨j :: τ₁, τ₂, ha, hb, ?_⟩
        simp only [List.length_cons]
        omega
    | succ i =>
      rw [cup_succ_cons] at h
      by_cases h1 : cup (i + 1) (fun s => a (j :: s)) b τ = 0
      · rw [h1, zero_add] at h
        obtain ⟨τ₁, τ₂, hb, ha, hl⟩ := ih i _ _ h
        refine ⟨j :: τ₂, j :: τ₁, ha, hb, ?_⟩
        simp only [List.length_cons]
        omega
      · obtain ⟨τ₁, τ₂, ha, hb, hl⟩ := ih (i + 1) _ _ h1
        refine ⟨j :: τ₁, τ₂, ha, hb, ?_⟩
        simp only [List.length_cons]
        omega

lemma cobdry_supp (c : Cochain V) (σ : List V) (h : cobdry c σ ≠ 0) :
    ∃ τ : List V, c τ ≠ 0 ∧ τ.length + 1 = σ.length := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ.eraseIdx i, hi, ?_⟩
  rw [List.length_eraseIdx_of_lt i.isLt]
  have := i.isLt
  omega


def sE (U : Finset ℕ) : ℕ → Bool := fun p => decide (p ∈ U ∨ Even ((U.filter (· < p)).card))

def sO (U : Finset ℕ) : ℕ → Bool := fun p => decide (p ∈ U ∨ Odd ((U.filter (· < p)).card))

def shE : ℕ ↪ ℕ := ⟨fun i => i + 1, fun i j => by simp⟩

lemma range_succ_shE (n : ℕ) : Finset.range (n + 1) = insert 0 ((Finset.range n).map shE) :=
  Finset.range_add_one' n

lemma mem_map_shE (U : Finset ℕ) (p : ℕ) : p + 1 ∈ U.map shE ↔ p ∈ U := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hx' : x = p := by
      have : x + 1 = p + 1 := hxe
      omega
    rw [← hx']
    exact hx
  · intro h
    exact ⟨p, h, rfl⟩

lemma zero_notMem_map_shE (U : Finset ℕ) : (0 : ℕ) ∉ U.map shE := by
  rw [Finset.mem_map]
  rintro ⟨x, -, hx⟩
  have : x + 1 = 0 := hx
  omega

lemma cnt_map_shE (U : Finset ℕ) (p : ℕ) :
    ((U.map shE).filter (· < p + 1)).card = (U.filter (· < p)).card := by
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  show x + 1 < p + 1 ↔ x < p
  omega

lemma cnt_insert_shE (U : Finset ℕ) (p : ℕ) :
    ((insert 0 (U.map shE)).filter (· < p + 1)).card = (U.filter (· < p)).card + 1 := by
  rw [Finset.filter_insert, if_pos (Nat.succ_pos p), Finset.card_insert_of_notMem, cnt_map_shE]
  intro h
  exact zero_notMem_map_shE U (Finset.mem_filter.mp h).1

lemma sel_true (τ : List V) : sel τ (fun _ => true) = τ := by
  induction τ with
  | nil => rfl
  | cons j τ ih => simp [sel, ih]

lemma sel_false (τ : List V) : sel τ (fun _ => false) = [] := by
  induction τ with
  | nil => rfl
  | cons j τ ih => simp [sel, ih]

lemma sE_empty : sE ∅ = fun _ => true := by
  funext p
  simp [sE]

lemma sO_empty : sO ∅ = fun _ => false := by
  funext p
  simp [sO]

lemma sel_E_map (U : Finset ℕ) (j : V) (τ : List V) :
    sel (j :: τ) (sE (U.map shE)) = j :: sel τ (sE U) := by
  have h0 : sE (U.map shE) 0 = true := by
    simp [sE]
  have hP : (fun p => sE (U.map shE) (p + 1)) = sE U := by
    funext p
    simp only [sE, mem_map_shE, cnt_map_shE]
  simp only [sel]
  rw [if_pos h0, hP]

lemma sel_O_map (U : Finset ℕ) (j : V) (τ : List V) :
    sel (j :: τ) (sO (U.map shE)) = sel τ (sO U) := by
  have h0 : sO (U.map shE) 0 = false := by
    have hz := zero_notMem_map_shE U
    simp only [sO, decide_eq_false_iff_not, not_or]
    refine ⟨hz, ?_⟩
    simp
  have hP : (fun p => sO (U.map shE) (p + 1)) = sO U := by
    funext p
    simp only [sO, mem_map_shE, cnt_map_shE]
  simp only [sel]
  rw [if_neg (by rw [h0]; exact Bool.false_ne_true), hP]

lemma sel_E_ins (U : Finset ℕ) (j : V) (τ : List V) :
    sel (j :: τ) (sE (insert 0 (U.map shE))) = j :: sel τ (sO U) := by
  have h0 : sE (insert 0 (U.map shE)) 0 = true := by
    simp [sE]
  have hP : (fun p => sE (insert 0 (U.map shE)) (p + 1)) = sO U := by
    funext p
    simp only [sE, sO, Finset.mem_insert, mem_map_shE, cnt_insert_shE, Nat.even_add_one,
      Nat.not_even_iff_odd, Nat.add_one_ne_zero, false_or]
  simp only [sel]
  rw [if_pos h0, hP]

lemma sel_O_ins (U : Finset ℕ) (j : V) (τ : List V) :
    sel (j :: τ) (sO (insert 0 (U.map shE))) = j :: sel τ (sE U) := by
  have h0 : sO (insert 0 (U.map shE)) 0 = true := by
    simp [sO]
  have hP : (fun p => sO (insert 0 (U.map shE)) (p + 1)) = sE U := by
    funext p
    simp only [sE, sO, Finset.mem_insert, mem_map_shE, cnt_insert_shE, Nat.odd_add_one,
      Nat.not_odd_iff_even, Nat.add_one_ne_zero, false_or]
  simp only [sel]
  rw [if_pos h0, hP]

lemma sum_split (n i : ℕ) (F : Finset ℕ → ZMod 2) :
    ∑ U ∈ (insert 0 ((Finset.range n).map shE)).powersetCard (i + 1), F U =
      ∑ U ∈ (Finset.range n).powersetCard (i + 1), F (U.map shE) +
      ∑ U ∈ (Finset.range n).powersetCard i, F (insert 0 (U.map shE)) := by
  have h0 : (0 : ℕ) ∉ (Finset.range n).map shE := zero_notMem_map_shE _
  have hdisj : Disjoint (((Finset.range n).map shE).powersetCard (i + 1))
      ((((Finset.range n).map shE).powersetCard i).image (insert 0)) := by
    rw [Finset.disjoint_left]
    intro U hU hU'
    rw [Finset.mem_image] at hU'
    obtain ⟨W, -, rfl⟩ := hU'
    exact h0 ((Finset.mem_powersetCard.mp hU).1 (Finset.mem_insert_self 0 W))
  have hinj : Set.InjOn (insert 0) (((Finset.range n).map shE).powersetCard i : Set (Finset ℕ)) := by
    intro W hW X hX hWX
    have hW0 : (0 : ℕ) ∉ W := fun h => h0 ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hW)).1 h)
    have hX0 : (0 : ℕ) ∉ X := fun h => h0 ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hX)).1 h)
    calc W = (insert 0 W).erase 0 := (Finset.erase_insert hW0).symm
      _ = (insert 0 X).erase 0 := by rw [hWX]
      _ = X := Finset.erase_insert hX0
  rw [Finset.powersetCard_succ_insert h0, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.powersetCard_map, Finset.powersetCard_map, Finset.sum_map, Finset.sum_map]
  rfl

lemma cup_closed (σ : List V) : ∀ (i : ℕ) (a b : Cochain V), cup i a b σ =
    ∑ U ∈ (Finset.range σ.length).powersetCard (i + 1), a (sel σ (sE U)) * b (sel σ (sO U)) := by
  induction σ with
  | nil =>
    intro i a b
    have h : (Finset.range 0).powersetCard (i + 1) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
    show cup i a b [] = ∑ U ∈ (Finset.range 0).powersetCard (i + 1), _
    rw [cup_nil, h, Finset.sum_empty]
  | cons j τ ih =>
    intro i a b
    show _ = ∑ U ∈ (Finset.range (τ.length + 1)).powersetCard (i + 1), _
    rw [range_succ_shE, sum_split]
    simp only [sel_E_map, sel_O_map, sel_E_ins, sel_O_ins]
    cases i with
    | zero =>
      rw [cup_zero_cons, ih 0, Finset.powersetCard_zero, Finset.sum_singleton, sE_empty, sO_empty,
        sel_true, sel_false]
      ring
    | succ i =>
      rw [cup_succ_cons, ih (i + 1), ih i]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end OMA.P_mo_414330

open OMA.P_mo_414330 in
theorem OMA.solution : type_of% @OMA.S_mo_414330.main := by
  intro V
  refine ⟨cup0_formula, fun i a b σ => cup_closed σ i a b, fun i a b => ?_, fun a b ha hb => ?_, fun x n hx A => ?_,
    fun x n A hA => ?_, fun x n hx A hA σ h => ?_⟩
  · funext σ
    exact (cob_formula σ).2 i a b
  · funext σ
    have e := (cob_formula σ).1 a b
    rw [ha, hb, mul_zero, mul_zero, add_zero, add_zero] at e
    exact e
  · have hk : n + 1 - x = n - x + 1 := by omega
    funext σ
    show cobdry (cup (n - x) A A + cup (n - x + 1) A (cobdry A)) σ =
      cup (n + 1 - x) (cobdry A) (cobdry A) σ +
        cup (n + 1 - x + 1) (cobdry A) (cobdry (cobdry A)) σ
    rw [hk, cobdry_cobdry, cup_zero_right, add_zero, cobdry_add, Pi.add_apply]
    generalize n - x = i
    have g2 := (cob_formula σ).2 i A (cobdry A)
    rw [cobdry_cobdry, cup_zero_right] at g2
    cases i with
    | zero =>
      have g1 := (cob_formula σ).1 A A
      linear_combination g1 + g2 +
        (cup 0 (cobdry A) A σ + cup 0 A (cobdry A) σ + A σ * A []) * h2
    | succ i =>
      have g1 := (cob_formula σ).2 i A A
      linear_combination g1 + g2 +
        (cup (i + 1) (cobdry A) A σ + cup (i + 1) A (cobdry A) σ + cup i A A σ) * h2
  · funext σ
    show cup (n - x) A A σ + cup (n - x + 1) A (cobdry A) σ = cup (n - x) A A σ
    rw [hA, cup_zero_right, add_zero]
  · have h' : cup (n - x) A A σ + cup (n - x + 1) A (cobdry A) σ ≠ 0 := h
    by_cases h1 : cup (n - x) A A σ = 0
    · rw [h1, zero_add] at h'
      obtain ⟨τ₁, τ₂, ha, hb, hl⟩ := cup_supp σ _ _ _ h'
      obtain ⟨τ₃, hc, hl3⟩ := cobdry_supp A τ₂ hb
      have e1 := hA τ₁ ha
      have e3 := hA τ₃ hc
      omega
    · obtain ⟨τ₁, τ₂, ha, hb, hl⟩ := cup_supp σ _ _ _ h1
      have e1 := hA τ₁ ha
      have e2 := hA τ₂ hb
      omega
