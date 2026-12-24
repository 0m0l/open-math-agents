import OMAReductions.R_mo_191526_R2

open Finset SimpleGraph OMA.S_mo_191526

private lemma sq_sum_blocks {α : Type} [DecidableEq α]
    (F : Finset (Finset (Fin 49))) (s : Finset α)
    (P : α → Finset (Fin 49) → Prop) [∀ a B, Decidable (P a B)] :
    ∑ B ∈ F, ∑ C ∈ F, ∑ a ∈ s, (if P a B ∧ P a C then (1 : ℕ) else 0) =
      ∑ a ∈ s, (F.filter fun B => P a B).card ^ 2 := by
  calc ∑ B ∈ F, ∑ C ∈ F, ∑ a ∈ s, (if P a B ∧ P a C then 1 else 0)
      = ∑ B ∈ F, ∑ a ∈ s, ∑ C ∈ F, (if P a B ∧ P a C then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ s, ∑ B ∈ F, ∑ C ∈ F, (if P a B ∧ P a C then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ a ∈ s, (F.filter fun B => P a B).card ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : ∀ B ∈ F, (∑ C ∈ F, if P a B ∧ P a C then 1 else 0) =
            if P a B then (F.filter fun C => P a C).card else 0 := by
          intro B _
          by_cases hP : P a B
          · simp only [hP, true_and, ↓reduceIte, Finset.card_filter]
          · simp only [hP, false_and, ↓reduceIte, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]

private lemma design_counts (F : Finset (Finset (Fin 49)))
    (hF : TwoIntersecting 49 13 1 4 F) (hcard : F.card = 196) :
    (∀ x : Fin 49, (F.filter fun B => x ∈ B).card = 52) ∧
    (∀ x y : Fin 49, x ≠ y → (F.filter fun B => x ∈ B ∧ y ∈ B).card = 13) := by
  have hsize : ∀ B ∈ F, B.card = 13 := hF.1
  have hinter : ∀ B ∈ F, ∀ C ∈ F, B ≠ C → (B ∩ C).card = 1 ∨ (B ∩ C).card = 4 := hF.2
  let r : Fin 49 → ℤ := fun x => ((F.filter fun B => x ∈ B).card : ℤ)
  let lam : Fin 49 → Fin 49 → ℤ := fun x y => ((F.filter fun B => x ∈ B ∧ y ∈ B).card : ℤ)
  have hlam_symm : ∀ x y : Fin 49, lam x y = lam y x := by
    intro x y
    change ((F.filter fun B => x ∈ B ∧ y ∈ B).card : ℤ) =
      ((F.filter fun B => y ∈ B ∧ x ∈ B).card : ℤ)
    exact congrArg (fun s : Finset (Finset (Fin 49)) => (s.card : ℤ))
      (Finset.ext fun B => by simp only [Finset.mem_filter, and_comm])
  have hsum_r_nat : ∑ x : Fin 49, (F.filter fun B => x ∈ B).card = 2548 := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin 49))) (t := F) (fun x B => x ∈ B)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    have hrhs : ∀ B ∈ F, (Finset.univ.filter fun x : Fin 49 => x ∈ B).card = 13 := by
      intro B hB
      have heq : (Finset.univ.filter fun x : Fin 49 => x ∈ B) = B := by
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [heq, hsize B hB]
    rw [Finset.sum_congr rfl hrhs, Finset.sum_const, smul_eq_mul, hcard] at h
    exact h.trans (by norm_num)
  have hsum_r : ∑ x : Fin 49, r x = 2548 := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hsum_r_nat
    simpa only [r, Nat.cast_sum, Nat.cast_ofNat] using h
  have hsum_lam_nat : ∀ x : Fin 49,
      ∑ y ∈ Finset.univ.erase x, (F.filter fun B => x ∈ B ∧ y ∈ B).card =
        12 * (F.filter fun B => x ∈ B).card := by
    intro x
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.univ.erase x) (t := F.filter fun B => x ∈ B) (fun y B => y ∈ B)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    have hl : ∀ y ∈ Finset.univ.erase x,
        ((F.filter fun B => x ∈ B).filter fun B => y ∈ B).card =
          (F.filter fun B => x ∈ B ∧ y ∈ B).card := by
      intro y _; rw [Finset.filter_filter]
    have hrhs : ∀ B ∈ F.filter (fun B => x ∈ B),
        ((Finset.univ.erase x).filter fun y => y ∈ B).card = 12 := by
      intro B hB
      have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
      have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
      have heq : ((Finset.univ.erase x).filter fun y => y ∈ B) = B.erase x :=
        Finset.ext fun y => by
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_comm]
      rw [heq, Finset.card_erase_of_mem hxB, hsize B hBF]
    rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hrhs,
      Finset.sum_const, smul_eq_mul, mul_comm] at h
    exact h
  have hsum_lam : ∀ x : Fin 49, ∑ y ∈ Finset.univ.erase x, lam x y = 12 * r x := by
    intro x
    have h := congrArg (Nat.cast : ℕ → ℤ) (hsum_lam_nat x)
    simpa only [lam, r, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using h
  have hS1_nat : ∑ B ∈ F, ∑ C ∈ F, (B ∩ C).card =
      ∑ x : Fin 49, (F.filter fun B => x ∈ B).card ^ 2 := by
    have h := sq_sum_blocks F (Finset.univ : Finset (Fin 49)) (fun x B => x ∈ B)
    rw [← h]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ => ?_
    have heq : B ∩ C = Finset.univ.filter fun x : Fin 49 => x ∈ B ∧ x ∈ C :=
      Finset.ext fun x => by simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq, Finset.card_filter]
  have hS1 : ∑ B ∈ F, ∑ C ∈ F, ((B ∩ C).card : ℤ) = ∑ x : Fin 49, r x ^ 2 := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hS1_nat
    simpa only [r, Nat.cast_sum, Nat.cast_pow] using h
  have hS2_nat : ∑ B ∈ F, ∑ C ∈ F, (B ∩ C).card * ((B ∩ C).card - 1) =
      ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (F.filter fun B => x ∈ B ∧ y ∈ B).card ^ 2 := by
    have hterm : ∀ B C : Finset (Fin 49),
        (B ∩ C).card * ((B ∩ C).card - 1) =
          ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x,
            if (x ∈ B ∧ y ∈ B) ∧ (x ∈ C ∧ y ∈ C) then 1 else 0 := by
      intro B C
      calc (B ∩ C).card * ((B ∩ C).card - 1)
          = ∑ x ∈ B ∩ C, ((B ∩ C).erase x).card := by
            have h1 : ∀ x ∈ B ∩ C, ((B ∩ C).erase x).card = (B ∩ C).card - 1 :=
              fun x hx => Finset.card_erase_of_mem hx
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
        _ = ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x,
              if x ∈ B ∩ C ∧ y ∈ B ∩ C then 1 else 0 := by
            have h1 : ∀ x : Fin 49,
                (∑ y ∈ Finset.univ.erase x, if x ∈ B ∩ C ∧ y ∈ B ∩ C then 1 else 0) =
                  if x ∈ B ∩ C then ((B ∩ C).erase x).card else 0 := by
              intro x
              by_cases hx : x ∈ B ∩ C
              · simp only [hx, true_and, ↓reduceIte, ← Finset.card_filter]
                exact congrArg Finset.card (Finset.ext fun y => by
                  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                    true_and, and_comm])
              · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
            rw [Finset.sum_congr rfl (fun x _ => h1 x), ← Finset.sum_filter]
            have heq : (Finset.univ.filter fun x : Fin 49 => x ∈ B ∩ C) = B ∩ C := by
              simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [heq]
        _ = ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x,
              if (x ∈ B ∧ y ∈ B) ∧ (x ∈ C ∧ y ∈ C) then 1 else 0 :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              simp only [Finset.mem_inter, and_and_and_comm]
    calc ∑ B ∈ F, ∑ C ∈ F, (B ∩ C).card * ((B ∩ C).card - 1)
        = ∑ B ∈ F, ∑ C ∈ F, ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x,
            if (x ∈ B ∧ y ∈ B) ∧ (x ∈ C ∧ y ∈ C) then 1 else 0 :=
          Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ => hterm B C
      _ = ∑ B ∈ F, ∑ x : Fin 49, ∑ C ∈ F, ∑ y ∈ Finset.univ.erase x,
            if (x ∈ B ∧ y ∈ B) ∧ (x ∈ C ∧ y ∈ C) then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : Fin 49, ∑ B ∈ F, ∑ C ∈ F, ∑ y ∈ Finset.univ.erase x,
            if (x ∈ B ∧ y ∈ B) ∧ (x ∈ C ∧ y ∈ C) then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x,
            (F.filter fun B => x ∈ B ∧ y ∈ B).card ^ 2 :=
          Finset.sum_congr rfl fun x _ =>
            sq_sum_blocks F (Finset.univ.erase x) (fun y B => x ∈ B ∧ y ∈ B)
  have hS2 : ∑ B ∈ F, ∑ C ∈ F, ((B ∩ C).card : ℤ) * (((B ∩ C).card : ℤ) - 1) =
      ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, lam x y ^ 2 := by
    have hcast : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      intro n
      cases n with
      | zero => norm_num
      | succ k => simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_right]
    have h := congrArg (Nat.cast : ℕ → ℤ) hS2_nat
    simpa only [lam, Nat.cast_sum, Nat.cast_pow, hcast] using h
  have herase_card : ∀ x : Fin 49, (Finset.univ.erase x : Finset (Fin 49)).card = 48 := by
    intro x
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  let g : Fin 49 → ℤ := fun x => r x - 52
  let V1 : ℤ := ∑ x : Fin 49, g x ^ 2
  let V2 : ℤ := ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (lam x y - 13) ^ 2
  have hsum_g : ∑ x : Fin 49, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_r]
    norm_num
  have hsum_lam_g : ∀ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (lam x y - 13) = 12 * g x := by
    intro x
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, herase_card x, nsmul_eq_mul, hsum_lam x]
    ring
  have hS1_eq : ∑ x : Fin 49, r x ^ 2 = V1 + 49 * 52 ^ 2 := by
    have h1 : ∀ x : Fin 49, r x ^ 2 = g x ^ 2 + 104 * g x + 52 ^ 2 := by
      intro x; dsimp [g]; ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_g]
    dsimp [V1]; ring
  have hS2_eq : ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, lam x y ^ 2 = V2 + 49 * 48 * 13 ^ 2 := by
    have h1 : ∀ x y : Fin 49, lam x y ^ 2 = (lam x y - 13) ^ 2 + 26 * (lam x y - 13) + 13 ^ 2 := by
      intro x y; ring
    have hinner : ∀ x : Fin 49, ∑ y ∈ Finset.univ.erase x, lam x y ^ 2 =
        (∑ y ∈ Finset.univ.erase x, (lam x y - 13) ^ 2) + 26 * (12 * g x) + 48 * 13 ^ 2 := by
      intro x
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        herase_card x, nsmul_eq_mul, hsum_lam_g x]
      ring
    simp only [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_g]
    dsimp [V2]; ring
  have hV2_eq : V2 = 4 * V1 := by
    have hpoly : ∀ B ∈ F, ∀ C ∈ F,
        ((B ∩ C).card : ℤ) * (((B ∩ C).card : ℤ) - 1) - 4 * ((B ∩ C).card : ℤ) + 4 =
          if B = C then 108 else 0 := by
      intro B hB C hC
      by_cases hBC : B = C
      · subst hBC; rw [Finset.inter_self, hsize B hB, if_pos rfl]; norm_num
      · rcases hinter B hB C hC hBC with h | h <;> simp only [hBC, h, ↓reduceIte] <;> norm_num
    have hsum_poly :
        (∑ B ∈ F, ∑ C ∈ F,
          (((B ∩ C).card : ℤ) * (((B ∩ C).card : ℤ) - 1) - 4 * ((B ∩ C).card : ℤ) + 4)) =
          21168 := by
      calc _ = ∑ B ∈ F, ∑ C ∈ F, (if B = C then (108 : ℤ) else 0) :=
            Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun C hC => hpoly B hB C hC
        _ = ∑ B ∈ F, (108 : ℤ) :=
            Finset.sum_congr rfl fun B hB => by simp only [Finset.sum_ite_eq, hB, ↓reduceIte]
        _ = 21168 := by simp only [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hcard, nsmul_eq_mul, hS2, hS1, hS2_eq, hS1_eq] at hsum_poly
    norm_num at hsum_poly
    linarith
  have hoff_symm : ∀ f : Fin 49 → Fin 49 → ℤ,
      ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, f x y =
        ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, f y x := by
    intro f
    have hrew : ∀ h : Fin 49 → Fin 49 → ℤ,
        ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, h x y =
          ∑ x : Fin 49, ∑ y : Fin 49, if x ≠ y then h x y else 0 := by
      intro h
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr
        (Finset.ext fun y => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
            true_and, ne_comm])
        fun _ _ => rfl
    rw [hrew f, hrew (fun x y => f y x), Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    exact if_congr ne_comm rfl rfl
  have hcross : ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (lam x y - 13) * (g x + g y) = 24 * V1 := by
    have h1 : ∀ x y : Fin 49,
        (lam x y - 13) * (g x + g y) = (lam x y - 13) * g x + (lam x y - 13) * g y := by
      intro x y; ring
    have hswap : ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (lam x y - 13) * g y =
        ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (lam x y - 13) * g x := by
      rw [hoff_symm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hlam_symm y x]
    have hhalf : ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (lam x y - 13) * g x = 12 * V1 := by
      calc ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (lam x y - 13) * g x
          = ∑ x : Fin 49, (∑ y ∈ Finset.univ.erase x, (lam x y - 13)) * g x :=
            Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ x : Fin 49, (12 * g x) * g x :=
            Finset.sum_congr rfl fun x _ => by rw [hsum_lam_g x]
        _ = 12 * V1 := by
            dsimp [V1]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
    simp only [h1, Finset.sum_add_distrib, hswap, hhalf]; ring
  have hgsq : ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (g x + g y) ^ 2 = 94 * V1 := by
    have h1 : ∀ x y : Fin 49, (g x + g y) ^ 2 = g x ^ 2 + g y ^ 2 + 2 * (g x * g y) := by
      intro x y; ring
    have hA : ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, g x ^ 2 = 48 * V1 := by
      simp only [Finset.sum_const, herase_card, nsmul_eq_mul, ← Finset.mul_sum]; rfl
    have hB : ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, g y ^ 2 = 48 * V1 := by
      rw [hoff_symm]; exact hA
    have hC : ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, g x * g y = -V1 := by
      have her : ∀ x : Fin 49, ∑ y ∈ Finset.univ.erase x, g y = -g x := by
        intro x
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 49)) g (Finset.mem_univ x)
        linarith [hsum_g]
      calc ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, g x * g y
          = ∑ x : Fin 49, g x * (∑ y ∈ Finset.univ.erase x, g y) :=
            Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ x : Fin 49, g x * (-g x) :=
            Finset.sum_congr rfl fun x _ => by rw [her x]
        _ = -V1 := by
            dsimp [V1]; rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
    have h2C : ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, 2 * (g x * g y) = -2 * V1 := by
      have hpull : ∀ x : Fin 49, ∑ y ∈ Finset.univ.erase x, 2 * (g x * g y) =
          2 * ∑ y ∈ Finset.univ.erase x, g x * g y := fun x => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl fun x _ => hpull x, ← Finset.mul_sum, hC]; ring
    simp only [h1, Finset.sum_add_distrib, hA, hB, h2C]; ring
  have hQ_eq :
      ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (4 * (lam x y - 13) - (g x + g y)) ^ 2 =
        -34 * V1 := by
    have h1 : ∀ x y : Fin 49,
        (4 * (lam x y - 13) - (g x + g y)) ^ 2 =
          16 * (lam x y - 13) ^ 2 - 8 * ((lam x y - 13) * (g x + g y)) + (g x + g y) ^ 2 := by
      intro x y; ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change 16 * V2 - 8 * (∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (lam x y - 13) * (g x + g y)) +
        (∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (g x + g y) ^ 2) = -34 * V1
    rw [hcross, hgsq, hV2_eq]; ring
  have hQ_nonneg :
      0 ≤ ∑ x : Fin 49, ∑ y ∈ Finset.univ.erase x, (4 * (lam x y - 13) - (g x + g y)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV1_nonneg : 0 ≤ V1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV1_zero : V1 = 0 := by linarith
  have hV2_zero : V2 = 0 := by linarith
  refine ⟨fun x => ?_, fun x y hxy => ?_⟩
  · have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (g i)).mp hV1_zero
      x (Finset.mem_univ x)
    have hg0 : g x = 0 := sq_eq_zero_iff.mp h
    dsimp [g, r] at hg0
    omega
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (lam i j - 13)).mp hV2_zero
      x (Finset.mem_univ x)
    have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (lam x j - 13)).mp h1 y hy
    have hl0 : lam x y - 13 = 0 := sq_eq_zero_iff.mp h2
    dsimp [lam] at hl0
    omega

private lemma block_counts (F : Finset (Finset (Fin 49)))
    (hF : TwoIntersecting 49 13 1 4 F) (hcard : F.card = 196)
    (hr_eq : ∀ x : Fin 49, (F.filter fun B => x ∈ B).card = 52)
    (hlam_eq : ∀ x y : Fin 49, x ≠ y → (F.filter fun B => x ∈ B ∧ y ∈ B).card = 13) :
    (∀ B ∈ F, (F.filter fun C => B ≠ C ∧ (B ∩ C).card = 1).card = 39) ∧
    (∀ x : Fin 49, ∀ B ∈ F,
      (F.filter fun C => x ∈ C ∧ B ≠ C ∧ (B ∩ C).card = 1).card =
        if x ∈ B then 3 else 13) ∧
    (∀ B ∈ F, ∀ C ∈ F, B ≠ C →
      (F.filter fun D => (B ≠ D ∧ (B ∩ D).card = 1) ∧ (C ≠ D ∧ (C ∩ D).card = 1)).card =
        if (B ∩ C).card = 1 then 2 else 9) := by
  have hsize : ∀ B ∈ F, B.card = 13 := hF.1
  have hinter : ∀ B ∈ F, ∀ C ∈ F, B ≠ C → (B ∩ C).card = 1 ∨ (B ∩ C).card = 4 := hF.2
  let adjF : Finset (Fin 49) → Finset (Fin 49) → ℤ :=
    fun B C => if B ≠ C ∧ (B ∩ C).card = 1 then 1 else 0
  have hinter_eq : ∀ B ∈ F, ∀ C ∈ F,
      ((B ∩ C).card : ℤ) = 4 - 3 * adjF B C + 9 * (if B = C then 1 else 0) := by
    intro B hB C hC
    by_cases hBC : B = C
    · subst hBC
      rw [Finset.inter_self, hsize B hB]
      simp only [adjF, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      norm_num
    · rcases hinter B hB C hC hBC with h | h
      · simp only [adjF, hBC, h, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        norm_num
      · have hne1 : (4 : ℕ) ≠ 1 := by decide
        simp only [adjF, hBC, h, hne1, and_false, ↓reduceIte]
        norm_num
  have hd1_eq : ∀ B ∈ F, (F.filter fun C => B ≠ C ∧ (B ∩ C).card = 1).card = 39 := by
    intro B hB
    have hsum_nat : ∑ C ∈ F, (B ∩ C).card = 676 := by
      calc ∑ C ∈ F, (B ∩ C).card
          = ∑ C ∈ F, ∑ x ∈ B, if x ∈ C then 1 else 0 :=
            Finset.sum_congr rfl fun C _ => by
              have heq : B ∩ C = B.filter fun x => x ∈ C :=
                (Finset.filter_mem_eq_inter).symm
              rw [heq, Finset.card_filter]
        _ = ∑ x ∈ B, ∑ C ∈ F, if x ∈ C then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ B, (F.filter fun C => x ∈ C).card :=
            Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
        _ = ∑ x ∈ B, 52 := Finset.sum_congr rfl fun x _ => hr_eq x
        _ = 676 := by simp only [Finset.sum_const, hsize B hB, smul_eq_mul]
    have hsum_int : ∑ C ∈ F, ((B ∩ C).card : ℤ) = 676 := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hsum_nat
      simpa only [Nat.cast_sum, Nat.cast_ofNat] using h
    have hsum_rhs : ∑ C ∈ F, ((B ∩ C).card : ℤ) =
        4 * 196 - 3 * ((F.filter fun C => B ≠ C ∧ (B ∩ C).card = 1).card : ℤ) + 9 := by
      rw [Finset.sum_congr rfl fun C hC => hinter_eq B hB C hC]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, hcard, nsmul_eq_mul, hB, ↓reduceIte, Finset.sum_ite_eq]
      have hadj_sum : ∑ C ∈ F, adjF B C =
          ((F.filter fun C => B ≠ C ∧ (B ∩ C).card = 1).card : ℤ) := by
        simp only [adjF, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hadj_sum]; ring
    omega
  refine ⟨hd1_eq, ?_, ?_⟩
  · intro x B hB
    have hsum_nat : ∑ C ∈ F.filter (fun C => x ∈ C), (B ∩ C).card =
        if x ∈ B then 208 else 169 := by
      calc ∑ C ∈ F.filter (fun C => x ∈ C), (B ∩ C).card
          = ∑ C ∈ F.filter (fun C => x ∈ C), ∑ y ∈ B, if y ∈ C then 1 else 0 :=
            Finset.sum_congr rfl fun C _ => by
              have heq : B ∩ C = B.filter fun y => y ∈ C :=
                (Finset.filter_mem_eq_inter).symm
              rw [heq, Finset.card_filter]
        _ = ∑ y ∈ B, ∑ C ∈ F.filter (fun C => x ∈ C), if y ∈ C then 1 else 0 := Finset.sum_comm
        _ = ∑ y ∈ B, (F.filter fun C => x ∈ C ∧ y ∈ C).card :=
            Finset.sum_congr rfl fun y _ => by
              rw [← Finset.card_filter, Finset.filter_filter]
        _ = ∑ y ∈ B, (13 + if x = y then 39 else 0) :=
            Finset.sum_congr rfl fun y _ => by
              by_cases hxy : x = y
              · subst hxy
                have heq : (F.filter fun C => x ∈ C ∧ x ∈ C) = F.filter fun C => x ∈ C :=
                  Finset.ext fun C => by simp only [Finset.mem_filter, and_self]
                rw [heq, hr_eq x]; simp only [↓reduceIte]
              · simp only [hxy, ↓reduceIte, add_zero, hlam_eq x y hxy]
        _ = if x ∈ B then 208 else 169 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, hsize B hB, smul_eq_mul,
              Finset.sum_ite_eq]
            by_cases hxB : x ∈ B <;> simp only [hxB, ↓reduceIte] <;> norm_num
    have hsum_int : ∑ C ∈ F.filter (fun C => x ∈ C), ((B ∩ C).card : ℤ) =
        if x ∈ B then 208 else 169 := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hsum_nat
      by_cases hxB : x ∈ B <;>
        simpa only [hxB, ↓reduceIte, Nat.cast_sum, Nat.cast_ofNat] using h
    have hsum_rhs : ∑ C ∈ F.filter (fun C => x ∈ C), ((B ∩ C).card : ℤ) =
        4 * 52 - 3 * ((F.filter fun C => x ∈ C ∧ B ≠ C ∧ (B ∩ C).card = 1).card : ℤ) +
          9 * (if x ∈ B then 1 else 0) := by
      rw [Finset.sum_congr rfl fun C hC => hinter_eq B hB C (Finset.mem_filter.mp hC).1]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, hr_eq x, nsmul_eq_mul]
      have hadj_sum : ∑ C ∈ F.filter (fun C => x ∈ C), adjF B C =
          ((F.filter fun C => x ∈ C ∧ B ≠ C ∧ (B ∩ C).card = 1).card : ℤ) := by
        simp only [adjF, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun C _ => ?_
        by_cases hxC : x ∈ C <;> simp only [hxC, true_and, false_and, ↓reduceIte]
      have hdiag : ∑ C ∈ F.filter (fun C => x ∈ C), (if B = C then (1 : ℤ) else 0) =
          if x ∈ B then 1 else 0 := by
        rw [Finset.sum_ite_eq]
        by_cases hxB : x ∈ B <;> simp only [Finset.mem_filter, hB, hxB, true_and, and_false, ↓reduceIte]
      rw [hadj_sum, hdiag]; ring
    by_cases hxB : x ∈ B <;> simp only [hxB, ↓reduceIte] at hsum_int hsum_rhs ⊢ <;> omega
  · intro B hB C hC hBC
    have hprod_nat : ∑ D ∈ F, (B ∩ D).card * (C ∩ D).card = 2197 + 39 * (B ∩ C).card := by
      calc ∑ D ∈ F, (B ∩ D).card * (C ∩ D).card
          = ∑ D ∈ F, (∑ x ∈ B, if x ∈ D then 1 else 0) * (∑ y ∈ C, if y ∈ D then 1 else 0) :=
            Finset.sum_congr rfl fun D _ => by
              have h1 : B ∩ D = B.filter fun x => x ∈ D := (Finset.filter_mem_eq_inter).symm
              have h2 : C ∩ D = C.filter fun y => y ∈ D := (Finset.filter_mem_eq_inter).symm
              rw [h1, h2, Finset.card_filter, Finset.card_filter]
        _ = ∑ D ∈ F, ∑ x ∈ B, ∑ y ∈ C, if x ∈ D ∧ y ∈ D then 1 else 0 :=
            Finset.sum_congr rfl fun D _ => by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;>
                simp only [hx, hy, true_and, false_and, and_false, ↓reduceIte, mul_one, mul_zero]
        _ = ∑ x ∈ B, ∑ D ∈ F, ∑ y ∈ C, if x ∈ D ∧ y ∈ D then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ B, ∑ y ∈ C, ∑ D ∈ F, if x ∈ D ∧ y ∈ D then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x ∈ B, ∑ y ∈ C, (13 + if x = y then 39 else 0) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [← Finset.card_filter]
              by_cases hxy : x = y
              · subst hxy
                have heq : (F.filter fun D => x ∈ D ∧ x ∈ D) = F.filter fun D => x ∈ D :=
                  Finset.ext fun D => by simp only [Finset.mem_filter, and_self]
                rw [heq, hr_eq x]; simp only [↓reduceIte]
              · simp only [hxy, ↓reduceIte, add_zero, hlam_eq x y hxy]
        _ = 2197 + 39 * (B ∩ C).card := by
            have hinner : ∀ x ∈ B, (∑ y ∈ C, (13 + if x = y then 39 else 0)) =
                169 + if x ∈ C then 39 else 0 := by
              intro x _
              simp only [Finset.sum_add_distrib, Finset.sum_const, hsize C hC, smul_eq_mul,
                Finset.sum_ite_eq]
            rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const,
              hsize B hB, smul_eq_mul, ← Finset.sum_filter]
            have heq : B.filter (fun x => x ∈ C) = B ∩ C := by simp only [Finset.filter_mem_eq_inter]
            rw [heq, Finset.sum_const, smul_eq_mul, mul_comm]; ring
    have hprod_int : ∑ D ∈ F, ((B ∩ D).card : ℤ) * ((C ∩ D).card : ℤ) =
        2197 + 39 * ((B ∩ C).card : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hprod_nat
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h
    let cn : ℤ :=
      ((F.filter fun D => (B ≠ D ∧ (B ∩ D).card = 1) ∧ (C ≠ D ∧ (C ∩ D).card = 1)).card : ℤ)
    have hcn_sum : ∑ D ∈ F, adjF B D * adjF C D = cn := by
      simp only [cn, adjF, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun D _ => ?_
      by_cases h1 : B ≠ D ∧ (B ∩ D).card = 1 <;>
        by_cases h2 : C ≠ D ∧ (C ∩ D).card = 1
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, mul_one]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), mul_zero]
      · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1), zero_mul]
      · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1), zero_mul]
    have hprod_rhs : ∑ D ∈ F, ((B ∩ D).card : ℤ) * ((C ∩ D).card : ℤ) =
        9 * cn - 54 * adjF B C + 2272 := by
      have hexp : ∀ D ∈ F, ((B ∩ D).card : ℤ) * ((C ∩ D).card : ℤ) =
          9 * (adjF B D * adjF C D) - 12 * adjF B D - 12 * adjF C D -
            27 * (if C = D then adjF B D else 0) - 27 * (if B = D then adjF C D else 0) +
            36 * (if B = D then 1 else 0) + 36 * (if C = D then 1 else 0) + 16 := by
        intro D hD
        rw [hinter_eq B hB D hD, hinter_eq C hC D hD]
        by_cases hBD : B = D
        · subst hBD
          simp only [adjF, hBC.symm, ne_eq, not_true_eq_false, false_and, ↓reduceIte, eq_self]
          ring
        · by_cases hCD : C = D
          · subst hCD
            simp only [adjF, hBC, ne_eq, not_true_eq_false, false_and, ↓reduceIte, eq_self]
            ring
          · simp only [hBD, hCD, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, hcard, nsmul_eq_mul, Finset.sum_ite_eq, hB, hC, ↓reduceIte]
      have hadjB : ∑ D ∈ F, adjF B D = 39 := by
        have h : ∑ D ∈ F, adjF B D =
            ((F.filter fun D => B ≠ D ∧ (B ∩ D).card = 1).card : ℤ) := by
          simp only [adjF, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [h, hd1_eq B hB]; norm_num
      have hadjC : ∑ D ∈ F, adjF C D = 39 := by
        have h : ∑ D ∈ F, adjF C D =
            ((F.filter fun D => C ≠ D ∧ (C ∩ D).card = 1).card : ℤ) := by
          simp only [adjF, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [h, hd1_eq C hC]; norm_num
      have hadj_symm : adjF C B = adjF B C := by
        simp only [adjF]
        exact if_congr (by rw [ne_comm, Finset.inter_comm]) rfl rfl
      rw [hcn_sum, hadjB, hadjC, hadj_symm]; ring
    have heq : 9 * cn - 54 * adjF B C + 2272 = 2197 + 39 * (4 - 3 * adjF B C) := by
      have h1 := hprod_rhs.symm.trans hprod_int
      rw [hinter_eq B hB C hC] at h1
      rw [if_neg hBC] at h1
      linarith
    by_cases h1 : (B ∩ C).card = 1
    · have hadj1 : adjF B C = 1 := if_pos ⟨hBC, h1⟩
      rw [hadj1] at heq
      rw [if_pos h1]
      dsimp [cn] at heq
      omega
    · have hadj0 : adjF B C = 0 := if_neg (fun h => h1 h.2)
      rw [hadj0] at heq
      rw [if_neg h1]
      have h9 : cn = 9 := by linarith
      dsimp only [cn] at h9
      exact_mod_cast h9

theorem OMA.solution : OMA.R_mo_191526_R2.H1 := by
  intro F hF hcard
  have hsize : ∀ B ∈ F, B.card = 13 := hF.1
  have hinter : ∀ B ∈ F, ∀ C ∈ F, B ≠ C → (B ∩ C).card = 1 ∨ (B ∩ C).card = 4 := hF.2
  obtain ⟨hr_eq, hlam_eq⟩ := design_counts F hF hcard
  obtain ⟨hd1_eq, hmix_eq, hpair_eq⟩ := block_counts F hF hcard hr_eq hlam_eq
  let G : SimpleGraph (Fin 49 ⊕ F) :=
    { Adj := fun u v =>
        match u, v with
        | Sum.inl _, Sum.inl _ => False
        | Sum.inl x, Sum.inr B => x ∈ B.1
        | Sum.inr B, Sum.inl x => x ∈ B.1
        | Sum.inr B, Sum.inr C => B.1 ≠ C.1 ∧ (B.1 ∩ C.1).card = 1
      symm := ⟨by
        intro u v
        cases u <;> cases v
        · exact id
        · exact id
        · exact id
        · exact fun ⟨hne, h1⟩ => ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
      loopless := ⟨by
        intro u
        cases u <;> simp only [not_false_eq_true, ne_eq, not_true_eq_false, false_and]⟩ }
  let decG : DecidableRel G.Adj := fun u v =>
    match u, v with
    | Sum.inl _, Sum.inl _ => isFalse id
    | Sum.inl x, Sum.inr B => inferInstanceAs (Decidable (x ∈ B.1))
    | Sum.inr B, Sum.inl x => inferInstanceAs (Decidable (x ∈ B.1))
    | Sum.inr B, Sum.inr C => inferInstanceAs (Decidable (B.1 ≠ C.1 ∧ (B.1 ∩ C.1).card = 1))
  letI : DecidableRel G.Adj := decG
  have hsub_card : ∀ (Q : Finset (Fin 49) → Prop) [DecidablePred Q],
      (Finset.univ.filter fun B : F => Q B.1).card = (F.filter Q).card := by
    intro Q _
    refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
    · intro B hB; exact Finset.mem_filter.mpr ⟨B.2, (Finset.mem_filter.mp hB).2⟩
    · intro B₁ _ B₂ _ h; exact Subtype.ext h
    · intro B hB; exact ⟨⟨B, (Finset.mem_filter.mp hB).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2⟩, rfl⟩
  have hcard_sum : ∀ (P : Fin 49 ⊕ F → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter fun x : Fin 49 => P (Sum.inl x)).card +
        (Finset.univ.filter fun B : F => P (Sum.inr B)).card := by
    intro P _
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  have hcn_card : ∀ v w : Fin 49 ⊕ F,
      Fintype.card (G.commonNeighbors v w) =
        (Finset.univ.filter fun x : Fin 49 => G.Adj v (Sum.inl x) ∧ G.Adj w (Sum.inl x)).card +
        (Finset.univ.filter fun B : F => G.Adj v (Sum.inr B) ∧ G.Adj w (Sum.inr B)).card := by
    intro v w
    calc Fintype.card (G.commonNeighbors v w)
        = Fintype.card {u : Fin 49 ⊕ F // G.Adj v u ∧ G.Adj w u} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun u => by
            simp only [SimpleGraph.commonNeighbors, Set.mem_inter_iff, SimpleGraph.mem_neighborSet])
      _ = (Finset.univ.filter fun u : Fin 49 ⊕ F => G.Adj v u ∧ G.Adj w u).card :=
          Fintype.card_subtype _
      _ = _ := hcard_sum _
  refine ⟨G, decG, ?_, Finset.univ.image Sum.inl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hcard]
    · intro v
      have hdeg : G.degree v =
          (Finset.univ.filter fun x : Fin 49 => G.Adj v (Sum.inl x)).card +
          (Finset.univ.filter fun B : F => G.Adj v (Sum.inr B)).card := by
        calc G.degree v
            = (Finset.univ.filter (G.Adj v)).card :=
              congrArg Finset.card (Finset.ext fun u => by
                simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter,
                  Finset.mem_univ, true_and])
          _ = _ := hcard_sum _
      rw [hdeg]
      cases v with
      | inl x =>
        change (Finset.univ.filter fun _ : Fin 49 => False).card +
          (Finset.univ.filter fun B : F => x ∈ B.1).card = 52
        rw [Finset.filter_false, Finset.card_empty, zero_add,
          hsub_card (fun B => x ∈ B), hr_eq x]
      | inr B =>
        change (Finset.univ.filter fun x : Fin 49 => x ∈ B.1).card +
          (Finset.univ.filter fun C : F => B.1 ≠ C.1 ∧ (B.1 ∩ C.1).card = 1).card = 52
        have h1 : (Finset.univ.filter fun x : Fin 49 => x ∈ B.1) = B.1 := by
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [h1, hsize B.1 B.2,
          hsub_card (fun C => B.1 ≠ C ∧ (B.1 ∩ C).card = 1), hd1_eq B.1 B.2]
    · intro v w hadj
      rw [hcn_card v w]
      cases v with
      | inl x =>
        cases w with
        | inl y => exact False.elim hadj
        | inr B =>
          have hxB : x ∈ B.1 := hadj
          change (Finset.univ.filter fun y : Fin 49 => False ∧ y ∈ B.1).card +
            (Finset.univ.filter fun C : F => x ∈ C.1 ∧ B.1 ≠ C.1 ∧ (B.1 ∩ C.1).card = 1).card = 3
          have h0 : (Finset.univ.filter fun y : Fin 49 => False ∧ y ∈ B.1) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun _ _ h => h.1
          rw [h0, Finset.card_empty, zero_add,
            hsub_card (fun C => x ∈ C ∧ B.1 ≠ C ∧ (B.1 ∩ C).card = 1),
            hmix_eq x B.1 B.2, if_pos hxB]
      | inr B =>
        cases w with
        | inl x =>
          have hxB : x ∈ B.1 := hadj
          change (Finset.univ.filter fun y : Fin 49 => y ∈ B.1 ∧ False).card +
            (Finset.univ.filter fun C : F =>
              (B.1 ≠ C.1 ∧ (B.1 ∩ C.1).card = 1) ∧ x ∈ C.1).card = 3
          have h0 : (Finset.univ.filter fun y : Fin 49 => y ∈ B.1 ∧ False) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun _ _ h => h.2
          rw [h0, Finset.card_empty, zero_add,
            hsub_card (fun C => (B.1 ≠ C ∧ (B.1 ∩ C).card = 1) ∧ x ∈ C)]
          have hcomm : (F.filter fun C => (B.1 ≠ C ∧ (B.1 ∩ C).card = 1) ∧ x ∈ C) =
              F.filter fun C => x ∈ C ∧ B.1 ≠ C ∧ (B.1 ∩ C).card = 1 :=
            Finset.ext fun C => by simp only [Finset.mem_filter]; tauto
          rw [hcomm, hmix_eq x B.1 B.2, if_pos hxB]
        | inr C =>
          obtain ⟨hBC, h1⟩ := hadj
          change (Finset.univ.filter fun x : Fin 49 => x ∈ B.1 ∧ x ∈ C.1).card +
            (Finset.univ.filter fun D : F =>
              (B.1 ≠ D.1 ∧ (B.1 ∩ D.1).card = 1) ∧ (C.1 ≠ D.1 ∧ (C.1 ∩ D.1).card = 1)).card = 3
          have hleft : (Finset.univ.filter fun x : Fin 49 => x ∈ B.1 ∧ x ∈ C.1) = B.1 ∩ C.1 :=
            Finset.ext fun x => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
          rw [hleft, h1,
            hsub_card (fun D => (B.1 ≠ D ∧ (B.1 ∩ D).card = 1) ∧ (C.1 ≠ D ∧ (C.1 ∩ D).card = 1)),
            hpair_eq B.1 B.2 C.1 C.2 hBC, if_pos h1]
    · intro v w hne hnot
      rw [hcn_card v w]
      cases v with
      | inl x =>
        cases w with
        | inl y =>
          have hxy : x ≠ y := fun h => hne (congrArg Sum.inl h)
          change (Finset.univ.filter fun _ : Fin 49 => False ∧ False).card +
            (Finset.univ.filter fun B : F => x ∈ B.1 ∧ y ∈ B.1).card = 13
          have h0 : (Finset.univ.filter fun _ : Fin 49 => False ∧ False) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun _ _ h => h.1
          rw [h0, Finset.card_empty, zero_add,
            hsub_card (fun B => x ∈ B ∧ y ∈ B), hlam_eq x y hxy]
        | inr B =>
          have hxB : x ∉ B.1 := hnot
          change (Finset.univ.filter fun y : Fin 49 => False ∧ y ∈ B.1).card +
            (Finset.univ.filter fun C : F => x ∈ C.1 ∧ B.1 ≠ C.1 ∧ (B.1 ∩ C.1).card = 1).card = 13
          have h0 : (Finset.univ.filter fun y : Fin 49 => False ∧ y ∈ B.1) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun _ _ h => h.1
          rw [h0, Finset.card_empty, zero_add,
            hsub_card (fun C => x ∈ C ∧ B.1 ≠ C ∧ (B.1 ∩ C).card = 1),
            hmix_eq x B.1 B.2, if_neg hxB]
      | inr B =>
        cases w with
        | inl x =>
          have hxB : x ∉ B.1 := hnot
          change (Finset.univ.filter fun y : Fin 49 => y ∈ B.1 ∧ False).card +
            (Finset.univ.filter fun C : F =>
              (B.1 ≠ C.1 ∧ (B.1 ∩ C.1).card = 1) ∧ x ∈ C.1).card = 13
          have h0 : (Finset.univ.filter fun y : Fin 49 => y ∈ B.1 ∧ False) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun _ _ h => h.2
          rw [h0, Finset.card_empty, zero_add,
            hsub_card (fun C => (B.1 ≠ C ∧ (B.1 ∩ C).card = 1) ∧ x ∈ C)]
          have hcomm : (F.filter fun C => (B.1 ≠ C ∧ (B.1 ∩ C).card = 1) ∧ x ∈ C) =
              F.filter fun C => x ∈ C ∧ B.1 ≠ C ∧ (B.1 ∩ C).card = 1 :=
            Finset.ext fun C => by simp only [Finset.mem_filter]; tauto
          rw [hcomm, hmix_eq x B.1 B.2, if_neg hxB]
        | inr C =>
          have hBC : B.1 ≠ C.1 := fun h => hne (congrArg Sum.inr (Subtype.ext h))
          have hnot1 : (B.1 ∩ C.1).card ≠ 1 := fun h1 => hnot ⟨hBC, h1⟩
          have h4 : (B.1 ∩ C.1).card = 4 :=
            (hinter B.1 B.2 C.1 C.2 hBC).resolve_left hnot1
          change (Finset.univ.filter fun x : Fin 49 => x ∈ B.1 ∧ x ∈ C.1).card +
            (Finset.univ.filter fun D : F =>
              (B.1 ≠ D.1 ∧ (B.1 ∩ D.1).card = 1) ∧ (C.1 ≠ D.1 ∧ (C.1 ∩ D.1).card = 1)).card = 13
          have hleft : (Finset.univ.filter fun x : Fin 49 => x ∈ B.1 ∧ x ∈ C.1) = B.1 ∩ C.1 :=
            Finset.ext fun x => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
          rw [hleft, h4,
            hsub_card (fun D => (B.1 ≠ D ∧ (B.1 ∩ D).card = 1) ∧ (C.1 ≠ D ∧ (C.1 ∩ D).card = 1)),
            hpair_eq B.1 B.2 C.1 C.2 hBC, if_neg hnot1]
  · intro u hu v hv _ hadj
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨y, rfl⟩ := hv
    exact hadj
  · simp only [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin]
