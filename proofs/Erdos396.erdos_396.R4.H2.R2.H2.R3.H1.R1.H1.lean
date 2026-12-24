import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1
import Mathlib

open Finset

namespace OMAR4DigAux

theorem digit_mod (p c m r : ℕ) (hp : 0 < p) (hr : r < m) :
    (c % p ^ m) / p ^ r % p = c / p ^ r % p := by
  have h : p ^ m = p ^ r * p ^ (m - r) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

theorem dcount (q : ℕ) (hq : 1 < q) :
    ∀ m, ((range (q ^ m)).filter (fun c => ∀ r < m, c / q ^ r % q ≠ q - 1)).card ≤ (q - 1) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hG : ((range q).filter (fun d => d ≠ q - 1)).card ≤ q - 1 := by
      calc _ ≤ (range (q - 1)).card := by
            apply card_le_card
            intro d hd
            rw [mem_filter, mem_range] at hd
            rw [mem_range]; omega
        _ = q - 1 := card_range _
    calc _ ≤ ((((range (q ^ m)).filter (fun c => ∀ r < m, c / q ^ r % q ≠ q - 1)) ×ˢ
          ((range q).filter (fun d => d ≠ q - 1))).image (fun x => x.1 + q ^ m * x.2)).card := by
          apply card_le_card
          intro c hc
          rw [mem_filter, mem_range] at hc
          rw [mem_image]
          have hpm : 0 < q ^ m := pow_pos (by omega) m
          have htop : c / q ^ m < q := by
            rw [Nat.div_lt_iff_lt_mul hpm, mul_comm, ← pow_succ]; exact hc.1
          refine ⟨(c % q ^ m, c / q ^ m), ?_, Nat.mod_add_div c (q ^ m)⟩
          rw [mem_product, mem_filter, mem_range, mem_filter, mem_range]
          refine ⟨⟨Nat.mod_lt _ hpm, fun r hr => ?_⟩, htop, ?_⟩
          · rw [digit_mod q c m r (by omega) hr]; exact hc.2 r (by omega)
          · have := hc.2 m (by omega)
            rwa [Nat.mod_eq_of_lt htop] at this
      _ ≤ _ := card_image_le
      _ = _ := card_product _ _
      _ ≤ (q - 1) ^ m * (q - 1) := Nat.mul_le_mul ih hG

theorem fib (Y Q A c : ℕ) (hQ : 0 < Q) :
    ((range Y).filter (fun z => (A + z) % Q = c)).card ≤ Y / Q + 1 := by
  calc ((range Y).filter (fun z => (A + z) % Q = c)).card ≤ (range (Y / Q + 1)).card := by
        refine card_le_card_of_injOn (fun z => z / Q) (fun z hz => ?_) (fun x hx y hy hxy => ?_)
        · rw [mem_coe, mem_filter, mem_range] at hz
          rw [mem_coe, mem_range]
          have := Nat.div_le_div_right (c := Q) hz.1.le
          show z / Q < Y / Q + 1
          omega
        · rw [mem_coe, mem_filter] at hx hy
          have h1 : x % Q = y % Q := by
            have h2 : A + x ≡ A + y [MOD Q] := hx.2.trans hy.2.symm
            exact Nat.ModEq.add_left_cancel' A h2
          have hxy' : x / Q = y / Q := hxy
          rw [← Nat.div_add_mod x Q, ← Nat.div_add_mod y Q, hxy', h1]
    _ = Y / Q + 1 := card_range _

theorem bern (q : ℕ) (hq : 1 ≤ q) : ∀ n, (q - 1) ^ n * (q - 1 + n) ≤ q ^ n * (q - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : c ^ n * c * (c + (n + 1)) ≤ c ^ n * ((c + n) * (c + 1)) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    have h2 : c ^ n * ((c + n) * (c + 1)) ≤ (c + 1) ^ n * c * (c + 1) := by
      calc c ^ n * ((c + n) * (c + 1)) = c ^ n * (c + n) * (c + 1) := by ring
        _ ≤ (c + 1) ^ n * c * (c + 1) := Nat.mul_le_mul_right _ ih
    rw [pow_succ, pow_succ]
    calc c ^ n * c * (c + (n + 1)) ≤ (c + 1) ^ n * c * (c + 1) := h1.trans h2
      _ = (c + 1) ^ n * (c + 1) * c := by ring

end OMAR4DigAux

open OMAR4DigAux in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1.H1 := by
  intro p hp K L hL
  have hp2 := hp.two_le
  have hqbig : 4 * K * L + 2 < p ^ (4 * K * L + 2) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 _)
  have hB : (8 * K * L + 1) * (p ^ (4 * K * L + 2) - 1) ^ (8 * K * L * (p ^ (4 * K * L + 2) - 1)) ≤
      (p ^ (4 * K * L + 2)) ^ (8 * K * L * (p ^ (4 * K * L + 2) - 1)) := by
    have h := bern (p ^ (4 * K * L + 2)) (by omega) (8 * K * L * (p ^ (4 * K * L + 2) - 1))
    generalize p ^ (4 * K * L + 2) = q at h hqbig ⊢
    generalize (q - 1) ^ (8 * K * L * (q - 1)) = Z at h ⊢
    generalize q ^ (8 * K * L * (q - 1)) = W at h ⊢
    have e : q - 1 + 8 * K * L * (q - 1) = (q - 1) * (8 * K * L + 1) := by ring
    rw [e] at h
    have h' : (8 * K * L + 1) * Z * (q - 1) ≤ W * (q - 1) := by
      calc (8 * K * L + 1) * Z * (q - 1) = Z * ((q - 1) * (8 * K * L + 1)) := by ring
        _ ≤ W * (q - 1) := h
    exact Nat.le_of_mul_le_mul_right h' (by omega)
  refine ⟨4 * K * L + 2, 4 * K * (1 + (p ^ (4 * K * L + 2) - 1) ^ (8 * K * L * (p ^ (4 * K * L + 2) - 1))),
    by omega, fun a T hT => ?_⟩
  generalize hq : p ^ (4 * K * L + 2) = q at hqbig hB hT ⊢
  generalize hr : 8 * K * L * (q - 1) = r at hB hT ⊢
  refine ⟨(range (L * T)).filter (fun z => (a + 1 + z) % q = 0 ∨
      ∀ j < r, (a + 1 + z) % q ^ r / q ^ j % q ≠ q - 1), ?_, ?_⟩
  · have hQ : 0 < q ^ r := pow_pos (by omega) r
    have hE1 : ((range (L * T)).filter (fun z => (a + 1 + z) % q = 0)).card ≤ L * T / q + 1 :=
      fib (L * T) q (a + 1) 0 (by omega)
    have hE2 : ((range (L * T)).filter (fun z =>
        ∀ j < r, (a + 1 + z) % q ^ r / q ^ j % q ≠ q - 1)).card ≤
        (L * T / q ^ r + 1) * (q - 1) ^ r := by
      calc _ ≤ (L * T / q ^ r + 1) *
            ((range (q ^ r)).filter (fun c => ∀ j < r, c / q ^ j % q ≠ q - 1)).card := by
            apply card_le_mul_card_image_of_maps_to (f := fun z => (a + 1 + z) % q ^ r)
            · intro z hz
              rw [mem_filter] at hz ⊢
              exact ⟨mem_range.mpr (Nat.mod_lt _ hQ), hz.2⟩
            · intro c _
              refine le_trans (card_le_card ?_) (fib (L * T) (q ^ r) (a + 1) c hQ)
              intro z hz
              rw [mem_filter] at hz ⊢
              exact ⟨(mem_filter.mp hz.1).1, hz.2⟩
        _ ≤ _ := Nat.mul_le_mul_left _ (dcount q (by omega) r)
    have hsplit := card_union_le ((range (L * T)).filter (fun z => (a + 1 + z) % q = 0))
      ((range (L * T)).filter (fun z => ∀ j < r, (a + 1 + z) % q ^ r / q ^ j % q ≠ q - 1))
    rw [← filter_or] at hsplit
    have hX := Nat.div_mul_le_self (L * T) q
    have hY := Nat.div_mul_le_self (L * T) (q ^ r)
    generalize L * T / q = X at hE1 hX
    generalize L * T / q ^ r = Y at hE2 hY
    generalize (q - 1) ^ r = Z at hE2 hB hT
    generalize q ^ r = W at hB hY hQ hsplit hE2 ⊢
    have hA : 4 * (K * X) ≤ T := by
      have h1 : L * (4 * (K * X)) ≤ L * T := by
        calc L * (4 * (K * X)) = (4 * K * L) * X := by ring
          _ ≤ q * X := Nat.mul_le_mul_right _ (by omega)
          _ = X * q := by ring
          _ ≤ L * T := hX
      exact Nat.le_of_mul_le_mul_left h1 hL
    have hB2 : 4 * (K * (Z * Y)) ≤ T := by
      have h1 : W * (L * (4 * (K * (Z * Y)))) ≤ W * (L * T) := by
        calc W * (L * (4 * (K * (Z * Y)))) = (4 * K * L * Z) * (Y * W) := by ring
          _ ≤ (4 * K * L * Z) * (L * T) := Nat.mul_le_mul_left _ hY
          _ = (L * T) * (4 * K * L * Z) := by ring
          _ ≤ (L * T) * W := Nat.mul_le_mul_left _ (by
            have : 4 * K * L * Z ≤ (8 * K * L + 1) * Z := Nat.mul_le_mul_right _ (by nlinarith)
            omega)
          _ = W * (L * T) := by ring
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h1 hQ) hL
    have hC : 4 * (K * (1 + Z)) ≤ T := by
      have : 4 * K * (1 + Z) = 4 * (K * (1 + Z)) := by ring
      omega
    have hE : K * (((range (L * T)).filter (fun z => (a + 1 + z) % q = 0 ∨
        ∀ j < r, (a + 1 + z) % W / q ^ j % q ≠ q - 1)).card) ≤ K * ((X + 1) + (Y + 1) * Z) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : K * ((X + 1) + (Y + 1) * Z) = K * X + K * (1 + Z) + K * (Z * Y) := by ring
    exact le_trans hE (show K * ((X + 1) + (Y + 1) * Z) ≤ T by omega)
  · intro z hz hzE
    dsimp only
    have h1 : ¬ ((a + 1 + z) % q = 0 ∨ ∀ j < r, (a + 1 + z) % q ^ r / q ^ j % q ≠ q - 1) :=
      fun h => hzE (mem_filter.mpr ⟨mem_range.mpr hz, h⟩)
    push_neg at h1
    obtain ⟨h2, j, hj, hdig⟩ := h1
    rw [digit_mod q (a + 1 + z) r j (by omega) hj] at hdig
    rw [show a + z + 1 = a + 1 + z by ring]
    refine ⟨fun hd => h2 ?_, j, hdig⟩
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.mul_mod_right]
