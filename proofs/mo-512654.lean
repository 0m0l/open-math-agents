import OMAStatements.S_mo_512654
import Mathlib

namespace OMA.Aux512654
open OMA.S_mo_512654 Nat Finset

instance xorComm : Std.Commutative (fun a b : ℕ => a ^^^ b) := ⟨xor_comm⟩
instance xorAssoc : Std.Associative (fun a b : ℕ => a ^^^ b) := ⟨xor_assoc⟩

def X {m : ℕ} (B : Finset (Index m)) : ℕ := B.fold (fun a b : ℕ => a ^^^ b) 0 (fun t => t.val)

theorem X_empty (m : ℕ) : X (∅ : Finset (Index m)) = 0 := rfl

theorem X_insert {m : ℕ} (B : Finset (Index m)) (a : Index m) (ha : a ∉ B) :
    X (insert a B) = a.val ^^^ X B := fold_insert ha

theorem X_lt {m : ℕ} (B : Finset (Index m)) : X B < 2 ^ m := by
  induction B using Finset.induction_on with
  | empty => simp [X_empty]
  | insert a B ha ih => rw [X_insert B a ha]; exact xor_lt_two_pow a.2 ih

theorem X_erase {m : ℕ} (B : Finset (Index m)) (a : Index m) (ha : a ∈ B) :
    X (B.erase a) = a.val ^^^ X B := by
  have h := X_insert (B.erase a) a (notMem_erase a B)
  rw [insert_erase ha] at h
  rw [h, ← xor_assoc, xor_self, zero_xor]

theorem X_symmDiff_single {m : ℕ} (B : Finset (Index m)) (a : Index m) :
    X (symmDiff B {a}) = a.val ^^^ X B := by
  by_cases ha : a ∈ B
  · have : symmDiff B {a} = B.erase a := by
      ext t; simp [mem_symmDiff]; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h2, h1⟩
        · exact absurd (h1 ▸ ha) h2
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩
    rw [this, X_erase B a ha]
  · have : symmDiff B {a} = insert a B := by
      ext t; simp [mem_symmDiff]; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr h1
        · exact Or.inl h1
      · rintro (h1 | h1)
        · exact Or.inr ⟨h1, h1 ▸ ha⟩
        · exact Or.inl ⟨h1, fun h => ha (h ▸ h1)⟩
    rw [this, X_insert B a ha]

def par (m k n : ℕ) : ℕ := ((range m).filter fun i => k.testBit i && n.testBit i).card

theorem par_succ (m k n : ℕ) :
    par (m+1) k n = par m k n + (if (k.testBit m && n.testBit m) = true then 1 else 0) := by
  unfold par
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

theorem par_xor (m k a b : ℕ) : par m k (a ^^^ b) % 2 = (par m k a + par m k b) % 2 := by
  induction m with
  | zero => simp [par]
  | succ m ih =>
    rw [par_succ, par_succ, par_succ, testBit_xor]
    cases k.testBit m <;> cases a.testBit m <;> cases b.testBit m <;> simp <;> omega

theorem par_zero (m k : ℕ) : par m k 0 = 0 := by simp [par]

theorem sgn_xor (m k a b : ℕ) :
    (-1:ℤ) ^ par m k (a ^^^ b) = (-1) ^ par m k a * (-1) ^ par m k b := by
  rw [neg_one_pow_eq_pow_mod_two, par_xor, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem walsh_eq (m : ℕ) (k t : Index m) : walshEntry m k t = (-1:ℤ) ^ par m k.val t.val := rfl

theorem prod_sgn (m k : ℕ) (B : Finset (Index m)) :
    ∏ t ∈ B, (-1:ℤ) ^ par m k t.val = (-1) ^ par m k (X B) := by
  induction B using Finset.induction_on with
  | empty => simp [X_empty, par_zero]
  | insert a B ha ih => rw [prod_insert ha, ih, X_insert B a ha, sgn_xor]

theorem sum_pm {m : ℕ} (B : Finset (Index m)) (f : Index m → ℤ) (hf : ∀ t, f t = 1 ∨ f t = -1) :
    (∏ t ∈ B, f t = 1 ∨ ∏ t ∈ B, f t = -1) ∧
      (4:ℤ) ∣ ∑ t ∈ B, f t - ((B.card : ℤ) + 1 - ∏ t ∈ B, f t) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha]
    obtain ⟨hP, hd⟩ := ih
    push_cast
    rcases hf a with h | h <;> rw [h] <;> rcases hP with hP | hP <;> rw [hP] at hd ⊢ <;>
      refine ⟨by norm_num, ?_⟩ <;> omega

theorem bits_low (m x i : ℕ) (hi : i < m) : (2 ^ m + x).testBit i = x.testBit i :=
  testBit_two_pow_add_gt hi x

theorem par_low (m k x : ℕ) : par m k (2 ^ m + x) = par m k x := by
  unfold par
  congr 1
  apply filter_congr
  intro i hi
  rw [bits_low m x i (Finset.mem_range.mp hi)]

theorem S_val (k : ℕ) : ∀ m : ℕ, (∑ t ∈ range (2 ^ m), (-1:ℤ) ^ par m k t = 0) ∨
    (∑ t ∈ range (2 ^ m), (-1:ℤ) ^ par m k t = 2 ^ m) := by
  intro m
  induction m with
  | zero => right; simp [par]
  | succ m ih =>
    rw [show 2 ^ (m+1) = 2 ^ m + 2 ^ m by ring, sum_range_add]
    have h1 : ∀ x ∈ range (2 ^ m), (-1:ℤ) ^ par (m+1) k x = (-1) ^ par m k x := by
      intro x hx
      rw [par_succ, testBit_lt_two_pow (Finset.mem_range.mp hx)]
      simp
    have h2 : ∀ x ∈ range (2 ^ m), (-1:ℤ) ^ par (m+1) k (2 ^ m + x) =
        (-1) ^ (if k.testBit m = true then 1 else 0) * (-1) ^ par m k x := by
      intro x hx
      rw [par_succ, par_low, testBit_two_pow_add_eq, testBit_lt_two_pow (Finset.mem_range.mp hx)]
      rw [pow_add, mul_comm]
      simp
    rw [sum_congr rfl h1, sum_congr rfl h2, ← mul_sum]
    rcases ih with h | h <;> rw [h]
    · left; simp
    · split_ifs
      · left; ring
      · right; ring

theorem S_mod (m : ℕ) (k : Index m) (hm : 3 ≤ m) : (8:ℤ) ∣ ∑ t : Index m, walshEntry m k t := by
  have : ∑ t : Index m, walshEntry m k t = ∑ t ∈ range (2 ^ m), (-1:ℤ) ^ par m k.val t :=
    Fin.sum_univ_eq_sum_range (fun t => (-1:ℤ) ^ par m k.val t) (2 ^ m)
  rw [this]
  rcases S_val k.val m with h | h <;> rw [h]
  · exact dvd_zero _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact ⟨2 ^ j, by rw [pow_add]; norm_num⟩

noncomputable def V (m : ℕ) (B : Finset (Index m)) (k : Index m) : ℤ :=
  ∑ t : Index m, walshEntry m k t * (if t ∈ B then (-1 : ℤ) else 1)

theorem V_eq (m : ℕ) (B : Finset (Index m)) (k : Index m) :
    V m B k = ∑ t : Index m, walshEntry m k t - 2 * ∑ t ∈ B, walshEntry m k t := by
  unfold V
  rw [← sum_filter_add_sum_filter_not univ (fun t => t ∈ B)]
  rw [← sum_filter_add_sum_filter_not univ (fun t => t ∈ B) (fun t => walshEntry m k t)]
  rw [filter_mem_eq_inter, univ_inter]
  have e1 : ∑ x ∈ B, walshEntry m k x * (if x ∈ B then (-1:ℤ) else 1) = -∑ x ∈ B, walshEntry m k x := by
    rw [← sum_neg_distrib]; apply sum_congr rfl; intro x hx; rw [if_pos hx]; ring
  have e2 : ∑ x ∈ Finset.univ.filter (fun t => t ∉ B), walshEntry m k x * (if x ∈ B then (-1:ℤ) else 1) =
      ∑ x ∈ Finset.univ.filter (fun t => t ∉ B), walshEntry m k x := by
    apply sum_congr rfl; intro x hx; rw [if_neg (Finset.mem_filter.mp hx).2]; ring
  rw [e1, e2]; ring

theorem walsh_pm (m : ℕ) (k t : Index m) : walshEntry m k t = 1 ∨ walshEntry m k t = -1 := by
  rw [walsh_eq]; rcases neg_one_pow_eq_or ℤ (par m k.val t.val) with h | h <;> simp [h]

theorem V_mod (m : ℕ) (hm : 3 ≤ m) (C : Finset (Index m)) (hX : X C = 0) (k : Index m) :
    (8:ℤ) ∣ V m C k + 2 * C.card := by
  rw [V_eq]
  obtain ⟨-, hd⟩ := sum_pm C (fun t => walshEntry m k t) (walsh_pm m k)
  have hP : ∏ t ∈ C, walshEntry m k t = 1 := by
    simp only [walsh_eq]; rw [prod_sgn, hX, par_zero, pow_zero]
  rw [hP] at hd
  have hS := S_mod m k hm
  obtain ⟨q, hq⟩ := hd
  obtain ⟨r, hr⟩ := hS
  exact ⟨r - q, by rw [hr]; linarith⟩

theorem V_flip (m : ℕ) (C : Finset (Index m)) (a k : Index m) :
    V m (symmDiff C {a}) k = V m C k + 2 ∨ V m (symmDiff C {a}) k = V m C k - 2 := by
  have hd : V m (symmDiff C {a}) k - V m C k =
      walshEntry m k a * ((if a ∈ symmDiff C {a} then (-1:ℤ) else 1) - (if a ∈ C then (-1:ℤ) else 1)) := by
    unfold V
    rw [← sum_sub_distrib]
    rw [sum_eq_single a]
    · ring
    · intro t _ hta
      have : (t ∈ symmDiff C {a}) ↔ t ∈ C := by
        simp [mem_symmDiff, hta]
      simp only [this]; ring
    · simp
  have hmem : a ∈ symmDiff C {a} ↔ a ∉ C := by simp [mem_symmDiff]
  rcases walsh_pm m k a with hw | hw <;> by_cases ha : a ∈ C <;>
    simp only [hw, ha, hmem, if_true, if_false, not_true, not_false_eq_true] at hd <;> omega

theorem sign_stable (v d : ℤ) (hv : (8:ℤ) ∣ v + 4 ∨ (8:ℤ) ∣ v + 6) (hd : d = 2 ∨ d = -2) :
    (0 ≤ v + d ↔ 0 ≤ v) := by
  omega

theorem key (m : ℕ) (hm : 3 ≤ m) (C : Finset (Index m)) (hX : X C = 0)
    (hC : C.card % 4 = 2 ∨ C.card % 4 = 3) (a : Index m) :
    observe m (symmDiff C {a}) = observe m C := by
  unfold observe
  congr 1
  funext k
  apply decide_eq_decide.mpr
  show 0 ≤ V m (symmDiff C {a}) k ↔ 0 ≤ V m C k
  have h8 := V_mod m hm C hX k
  have hv : (8:ℤ) ∣ V m C k + 4 ∨ (8:ℤ) ∣ V m C k + 6 := by
    rcases hC with h | h <;> [left; right] <;> omega
  rcases V_flip m C a k with h | h <;> rw [h]
  · exact sign_stable _ 2 hv (Or.inl rfl)
  · rw [sub_eq_add_neg]; exact sign_stable _ (-2) hv (Or.inr rfl)

open scoped symmDiff

theorem mem_inputs {m : ℕ} (B : Finset (Index m)) : B ∈ inputs m ↔ ∀ t ∈ B, t.val ≠ 0 := by
  simp [inputs]

theorem card_sd {m : ℕ} (A B : Finset (Index m)) : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 : A ∆ B = (A \ B) ∪ (B \ A) := rfl
  have h2 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have h3 := card_sdiff_add_card_inter A B
  have h4 := card_sdiff_add_card_inter B A
  rw [h1, card_union_of_disjoint h2, inter_comm B A] at *
  omega

theorem X_sd {m : ℕ} (B D : Finset (Index m)) : X (B ∆ D) = X B ^^^ X D := by
  induction D using Finset.induction_on with
  | empty => rw [X_empty, xor_zero, show B ∆ ∅ = B from symmDiff_bot B]
  | insert a D ha ih =>
    have : B ∆ insert a D = (B ∆ D) ∆ {a} := by
      ext t
      simp only [mem_symmDiff, mem_insert, mem_singleton]
      by_cases h : t = a
      · subst h; tauto
      · tauto
    rw [this, X_symmDiff_single, ih, X_insert D a ha]
    rw [xor_comm a.val, xor_assoc, xor_comm a.val]

theorem sd_mem_inputs {m : ℕ} (B D : Finset (Index m)) (hB : B ∈ inputs m) (hD : D ∈ inputs m) :
    B ∆ D ∈ inputs m := by
  rw [mem_inputs] at *
  intro t ht
  rcases Finset.mem_symmDiff.1 ht with ⟨h, -⟩ | ⟨h, -⟩
  · exact hB t h
  · exact hD t h

theorem single_mem_inputs {m : ℕ} (a : Index m) (ha : a.val ≠ 0) : ({a} : Finset (Index m)) ∈ inputs m := by
  rw [mem_inputs]; intro t ht; rw [Finset.mem_singleton.1 ht]; exact ha

/-- the main counting bound (i): -/
theorem count1 (m : ℕ) :
    (inputs m).card ≤ ((inputs m).filter fun C => X C = 0).card * 2 ^ m := by
  classical
  let f : Finset (Index m) → Finset (Index m) × Index m := fun B =>
    (if X B = 0 then B else B ∆ {(⟨X B, X_lt B⟩ : Index m)}, ⟨X B, X_lt B⟩)
  have hmaps : ∀ B ∈ inputs m, f B ∈ ((inputs m).filter fun C => X C = 0) ×ˢ (univ : Finset (Index m)) := by
    intro B hB
    simp only [mem_product, mem_univ, and_true, mem_filter, f]
    split_ifs with h
    · exact ⟨hB, h⟩
    · refine ⟨sd_mem_inputs _ _ hB (single_mem_inputs _ h), ?_⟩
      rw [X_symmDiff_single]; exact xor_self _
  have hinj : Set.InjOn f (inputs m) := by
    intro B1 _ B2 _ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hx : X B1 = X B2 := congrArg Fin.val h2
    by_cases h0 : X B1 = 0
    · rw [if_pos h0, if_pos (hx ▸ h0)] at h1; exact h1
    · rw [if_neg h0, if_neg (hx ▸ h0)] at h1
      have h3 : (⟨X B1, X_lt B1⟩ : Index m) = ⟨X B2, X_lt B2⟩ := h2
      rw [h3] at h1
      exact symmDiff_left_injective _ h1
  have := card_le_card_of_injOn f hmaps hinj
  rw [card_product, card_univ, Fintype.card_fin] at this
  exact this

def cls (n : ℕ) : Prop := n % 4 = 2 ∨ n % 4 = 3

instance (n : ℕ) : Decidable (cls n) := by unfold cls; infer_instance

/-- counting (ii) -/
theorem count2 (m : ℕ) (T W : Finset (Index m)) (hT : T ∈ inputs m) (hW : W ∈ inputs m)
    (hXT : X T = 0) (hXW : X W = 0) (hTc : T.card = 4) (hWT : (W ∩ T).card = 1) :
    ((inputs m).filter fun C => X C = 0).card ≤
      4 * ((inputs m).filter fun C => X C = 0 ∧ cls C.card).card := by
  classical
  set Z0 := (inputs m).filter fun C => X C = 0 with hZ0
  set Zo := Z0.filter fun C => (C ∩ T).card % 2 = 1 with hZo
  set Ze := Z0.filter fun C => ¬ (C ∩ T).card % 2 = 1 with hZe
  have hsplit : Zo.card + Ze.card = Z0.card := card_filter_add_card_filter_not (fun C => (C ∩ T).card % 2 = 1)
  have mem0 : ∀ C D, C ∈ Z0 → D ∈ inputs m → X D = 0 → C ∆ D ∈ Z0 := by
    intro C D hC hD hXD
    rw [hZ0, mem_filter] at hC ⊢
    exact ⟨sd_mem_inputs _ _ hC.1 hD, by rw [X_sd, hC.2, hXD]; rfl⟩
  have par : ∀ C : Finset (Index m), ((C ∆ W) ∩ T).card % 2 ≠ (C ∩ T).card % 2 := by
    intro C
    have e : (C ∆ W) ∩ T = (C ∩ T) ∆ (W ∩ T) := inf_symmDiff_distrib_right C W T
    have := card_sd (C ∩ T) (W ∩ T)
    rw [e]; omega
  have hEO : Ze.card ≤ Zo.card := by
    apply card_le_card_of_injOn (fun C => C ∆ W)
    · intro C hC
      simp only [mem_coe] at hC ⊢
      rw [hZe, mem_filter] at hC
      rw [hZo, mem_filter]
      refine ⟨mem0 _ _ hC.1 hW hXW, ?_⟩
      have := par C; omega
    · intro C1 _ C2 _ h; exact symmDiff_left_injective W h
  set Zo23 := Zo.filter fun C => cls C.card with hZo23
  set Zo01 := Zo.filter fun C => ¬ cls C.card with hZo01
  have hsplit2 : Zo23.card + Zo01.card = Zo.card := card_filter_add_card_filter_not (fun C : Finset (Index m) => cls C.card)
  have h01 : Zo01.card ≤ Zo23.card := by
    apply card_le_card_of_injOn (fun C => C ∆ T)
    · intro C hC
      simp only [mem_coe] at hC ⊢
      rw [hZo01, mem_filter, hZo, mem_filter] at hC
      rw [hZo23, mem_filter, hZo, mem_filter]
      have hc1 := card_sd C T
      have e : (C ∆ T) ∩ T = (C ∩ T) ∆ T := by
        have := inf_symmDiff_distrib_right C T T
        rwa [inf_idem] at this
      have hc2 := card_sd (C ∩ T) T
      have e2 : (C ∩ T) ∩ T = C ∩ T := by rw [inter_assoc, inter_self]
      rw [e2] at hc2
      refine ⟨⟨mem0 _ _ hC.1.1 hT hXT, ?_⟩, ?_⟩
      · rw [e]; have := hC.1.2; omega
      · have := hC.1.2; have h3 := hC.2; unfold cls at h3 ⊢; omega
    · intro C1 _ C2 _ h; exact symmDiff_left_injective T h
  have hsub : Zo23 ⊆ (inputs m).filter fun C => X C = 0 ∧ cls C.card := by
    intro C hC
    rw [hZo23, mem_filter, hZo, mem_filter, hZ0, mem_filter] at hC
    rw [mem_filter]
    exact ⟨hC.1.1.1, hC.1.1.2, hC.2⟩
  have := card_le_card hsub
  omega

theorem signal_inj (m : ℕ) (B1 B2 : Finset (Index m)) (h : signal m B1 = signal m B2) : B1 = B2 := by
  unfold signal at h
  have h2 := List.ofFn_injective h
  ext t
  have := congrFun h2 t
  simp only [decide_eq_decide] at this
  exact not_iff_not.mp this

theorem count3 (m : ℕ) (hm : 1 ≤ m)
    (hkey : ∀ C : Finset (Index m), X C = 0 → cls C.card → ∀ a : Index m, observe m (C ∆ {a}) = observe m C)
    (decode : List Bool → List Bool) :
    ((inputs m).filter fun B => decode (observe m B) = signal m B).card +
      (2 ^ m - 1) * ((inputs m).filter fun C => X C = 0 ∧ cls C.card).card ≤
      ((inputs m).filter fun C => X C = 0 ∧ cls C.card).card + (inputs m).card := by
  classical
  set Z' := (inputs m).filter fun C => X C = 0 ∧ cls C.card with hZ'
  set cor := (inputs m).filter fun B => decode (observe m B) = signal m B with hcor
  have hpos : 0 < 2 ^ m := by positivity
  set z0 : Index m := ⟨0, hpos⟩
  set NZ := (univ : Finset (Index m)).erase z0 with hNZ
  have hNZc : NZ.card = 2 ^ m - 1 := by
    rw [hNZ, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hNZm : ∀ a ∈ NZ, a.val ≠ 0 := by
    intro a ha h; rw [hNZ, mem_erase] at ha; exact ha.1 (Fin.ext h)
  set Bad := (Z' ×ˢ NZ).image (fun p => p.1 ∆ {p.2}) with hBad
  have hXZ : ∀ C ∈ Z', X C = 0 := by
    intro C hC; rw [hZ', mem_filter] at hC; exact hC.2.1
  have hXbad : ∀ p ∈ Z' ×ˢ NZ, X (p.1 ∆ {p.2}) = p.2.val := by
    intro p hp
    rw [mem_product] at hp
    rw [X_symmDiff_single, hXZ _ hp.1, Nat.xor_zero]
  have hBadc : Bad.card = Z'.card * (2 ^ m - 1) := by
    rw [hBad, Finset.card_image_of_injOn, card_product, hNZc]
    intro p hp q hq h
    have h1 := hXbad p hp
    have h2 := hXbad q hq
    simp only at h
    rw [h] at h1
    have e2 : p.2 = q.2 := Fin.ext (h1.symm.trans h2)
    rw [e2] at h
    exact Prod.ext (symmDiff_left_injective _ h) e2
  have hBadsub : Bad ⊆ inputs m := by
    intro B hB
    rw [hBad, mem_image] at hB
    obtain ⟨p, hp, rfl⟩ := hB
    rw [mem_product] at hp
    rw [hZ', mem_filter] at hp
    exact sd_mem_inputs _ _ hp.1.1 (single_mem_inputs _ (hNZm _ hp.2))
  have hg : ((cor ∩ Bad)).card ≤ Z'.card := by
    apply card_le_card_of_injOn (fun B => B ∆ {(⟨X B, X_lt B⟩ : Index m)})
    · intro B hB
      simp only [mem_coe, mem_inter] at hB ⊢
      obtain ⟨-, hB⟩ := hB
      rw [hBad, mem_image] at hB
      obtain ⟨p, hp, rfl⟩ := hB
      have hx := hXbad p hp
      have : (⟨X (p.1 ∆ {p.2}), X_lt _⟩ : Index m) = p.2 := Fin.ext hx
      rw [this, symmDiff_symmDiff_cancel_right]
      exact (Finset.mem_product.1 hp).1
    · intro B1 hB1 B2 hB2 h
      simp only [mem_coe, mem_inter] at hB1 hB2
      have obs_eq : ∀ B, B ∈ Bad → observe m B = observe m (B ∆ {(⟨X B, X_lt B⟩ : Index m)}) := by
        intro B hB
        rw [hBad, mem_image] at hB
        obtain ⟨p, hp, rfl⟩ := hB
        have hx := hXbad p hp
        have : (⟨X (p.1 ∆ {p.2}), X_lt _⟩ : Index m) = p.2 := Fin.ext hx
        rw [this, symmDiff_symmDiff_cancel_right]
        have hp1 := (Finset.mem_product.1 hp).1
        rw [hZ', mem_filter] at hp1
        exact hkey _ hp1.2.1 hp1.2.2 _
      have c1 := hB1.1; have c2 := hB2.1
      rw [hcor, mem_filter] at c1 c2
      apply signal_inj m
      rw [← c1.2, ← c2.2, obs_eq _ hB1.2, obs_eq _ hB2.2]
      simp only at h
      rw [h]
  have hcsplit := card_inter_add_card_sdiff cor Bad
  have hsd : (cor \ Bad).card ≤ (inputs m \ Bad).card :=
    card_le_card (sdiff_subset_sdiff (filter_subset _ _) le_rfl)
  have hsd2 := card_sdiff_of_subset hBadsub
  have hle := card_le_card hBadsub
  rw [hBadc] at hsd2 hle
  have : (2 ^ m - 1) * Z'.card = Z'.card * (2 ^ m - 1) := mul_comm _ _
  omega


theorem rate_le (m : ℕ) (hm : 4 ≤ m) (decode : List Bool → List Bool) :
    successRate decode m ≤ 25 / 32 := by
  classical
  have h16 : 16 ≤ 2 ^ m := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hl : ∀ n, n < 16 → n < 2 ^ m := fun n hn => lt_of_lt_of_le hn h16
  let e : ℕ → Index m := fun n => if h : n < 2 ^ m then ⟨n, h⟩ else ⟨0, by positivity⟩
  have ev : ∀ n, n < 16 → (e n).val = n := by
    intro n hn; simp only [e, dif_pos (hl n hn)]
  have ne : ∀ i j, i < 16 → j < 16 → i ≠ j → e i ≠ e j := by
    intro i j hi hj hij h; apply hij; rw [← ev i hi, ← ev j hj, h]
  set T : Finset (Index m) := insert (e 1) (insert (e 2) (insert (e 4) {e 7})) with hT
  set W : Finset (Index m) := insert (e 1) (insert (e 8) {e 9}) with hW
  have n12 := ne 1 2 (by norm_num) (by norm_num) (by norm_num)
  have n14 := ne 1 4 (by norm_num) (by norm_num) (by norm_num)
  have n17 := ne 1 7 (by norm_num) (by norm_num) (by norm_num)
  have n24 := ne 2 4 (by norm_num) (by norm_num) (by norm_num)
  have n27 := ne 2 7 (by norm_num) (by norm_num) (by norm_num)
  have n47 := ne 4 7 (by norm_num) (by norm_num) (by norm_num)
  have n18 := ne 1 8 (by norm_num) (by norm_num) (by norm_num)
  have n19 := ne 1 9 (by norm_num) (by norm_num) (by norm_num)
  have n89 := ne 8 9 (by norm_num) (by norm_num) (by norm_num)
  have n82 := ne 8 2 (by norm_num) (by norm_num) (by norm_num)
  have n84 := ne 8 4 (by norm_num) (by norm_num) (by norm_num)
  have n87 := ne 8 7 (by norm_num) (by norm_num) (by norm_num)
  have n92 := ne 9 2 (by norm_num) (by norm_num) (by norm_num)
  have n94 := ne 9 4 (by norm_num) (by norm_num) (by norm_num)
  have n97 := ne 9 7 (by norm_num) (by norm_num) (by norm_num)
  have m4 : e 4 ∉ ({e 7} : Finset (Index m)) := by simpa using n47
  have m2 : e 2 ∉ insert (e 4) ({e 7} : Finset (Index m)) := by simp [n24, n27]
  have m1 : e 1 ∉ insert (e 2) (insert (e 4) ({e 7} : Finset (Index m))) := by simp [n12, n14, n17]
  have m8 : e 8 ∉ ({e 9} : Finset (Index m)) := by simpa using n89
  have m1' : e 1 ∉ insert (e 8) ({e 9} : Finset (Index m)) := by simp [n18, n19]
  have hXT : X T = 0 := by
    rw [hT, X_insert _ _ m1, X_insert _ _ m2, X_insert _ _ m4,
      show ({e 7} : Finset (Index m)) = insert (e 7) ∅ from rfl,
      X_insert _ _ (notMem_empty _), X_empty, ev 1 (by norm_num), ev 2 (by norm_num),
      ev 4 (by norm_num), ev 7 (by norm_num)]
    rfl
  have hXW : X W = 0 := by
    rw [hW, X_insert _ _ m1', X_insert _ _ m8,
      show ({e 9} : Finset (Index m)) = insert (e 9) ∅ from rfl,
      X_insert _ _ (notMem_empty _), X_empty, ev 1 (by norm_num), ev 8 (by norm_num),
      ev 9 (by norm_num)]
    rfl
  have hTc : T.card = 4 := by
    rw [hT, card_insert_of_notMem m1, card_insert_of_notMem m2,
      card_insert_of_notMem m4, card_singleton]
  have hWT : (W ∩ T).card = 1 := by
    have : W ∩ T = {e 1} := by
      ext t
      simp only [hW, hT, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1 | h1 | h1, h2⟩
        · exact h1
        · subst h1; rcases h2 with h | h | h | h
          · exact absurd h.symm n18
          · exact absurd h n82
          · exact absurd h n84
          · exact absurd h n87
        · subst h1; rcases h2 with h | h | h | h
          · exact absurd h.symm n19
          · exact absurd h n92
          · exact absurd h n94
          · exact absurd h n97
      · intro h; exact ⟨Or.inl h, Or.inl h⟩
    rw [this, card_singleton]
  have hin : ∀ S : Finset (Index m), (∀ t ∈ S, ∃ n, n < 16 ∧ n ≠ 0 ∧ t = e n) → S ∈ inputs m := by
    intro S hS
    rw [mem_inputs]
    intro t ht
    obtain ⟨n, hn, hn0, rfl⟩ := hS t ht
    rw [ev n hn]; exact hn0
  have hTi : T ∈ inputs m := by
    apply hin; intro t ht
    simp only [hT, mem_insert, mem_singleton] at ht
    rcases ht with h | h | h | h
    · exact ⟨1, by norm_num, by norm_num, h⟩
    · exact ⟨2, by norm_num, by norm_num, h⟩
    · exact ⟨4, by norm_num, by norm_num, h⟩
    · exact ⟨7, by norm_num, by norm_num, h⟩
  have hWi : W ∈ inputs m := by
    apply hin; intro t ht
    simp only [hW, mem_insert, mem_singleton] at ht
    rcases ht with h | h | h
    · exact ⟨1, by norm_num, by norm_num, h⟩
    · exact ⟨8, by norm_num, by norm_num, h⟩
    · exact ⟨9, by norm_num, by norm_num, h⟩
  have c1 := count1 m
  have c2 := count2 m T W hTi hWi hXT hXW hTc hWT
  have c3 := count3 m (by omega) (fun C hX hc a => key m (by omega) C hX hc a) decode
  set I := (inputs m).card
  set Z := ((inputs m).filter fun C => X C = 0 ∧ cls C.card).card
  set c := ((inputs m).filter fun B => decode (observe m B) = signal m B).card
  set Z0 := ((inputs m).filter fun C => X C = 0).card
  have hIpos : 0 < I := by
    apply Finset.card_pos.2
    exact ⟨∅, by rw [mem_inputs]; simp⟩
  obtain ⟨N1, hN1⟩ : ∃ N1, 2 ^ m = N1 + 1 := ⟨2 ^ m - 1, by omega⟩
  rw [hN1] at c1 c3
  simp only [add_sub_cancel] at c3
  have h15 : 15 ≤ N1 := by omega
  have key32 : 32 * c ≤ 25 * I := by
    have a1 : I ≤ 4 * Z * (N1 + 1) := by nlinarith
    nlinarith
  unfold successRate
  rw [div_le_iff₀ (by exact_mod_cast hIpos)]
  have : (32 : ℝ) * c ≤ 25 * I := by exact_mod_cast key32
  linarith

end OMA.Aux512654

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512654.main) := by
  rintro ⟨decode, -, ht⟩
  have hev : ∀ᶠ m in Filter.atTop, (25 / 32 : ℝ) < OMA.S_mo_512654.successRate decode m :=
    ht.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  have h1 := hM (max M 4) (le_max_left _ _)
  have h2 := OMA.Aux512654.rate_le (max M 4) (le_max_right _ _) decode
  linarith
