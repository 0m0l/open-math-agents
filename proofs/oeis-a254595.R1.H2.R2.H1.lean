import OMAReductions.R_oeis_a254595_R1_H2_R2
import Mathlib

namespace OMA.A254595R1H2R2H1

open OMA.S_oeis_a254595

def C (z : ℕ) : ℕ := if z = 0 then 1 else 6 * z - 1

def G (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (2 * t.1 + 1, 6 * t.2.1 + 1, C t.2.2)

def E (p : ℕ × ℕ) : ℕ × ℕ × ℕ := (p.1, p.2, 1)

def S (m : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t : ℕ × ℕ × ℕ | t.1 * (t.1 + 1) + t.2.1 * (3 * t.2.1 + 1) / 2 + t.2.2 * (3 * t.2.2 - 1) / 2 = m}

def B1 (m : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t : ℕ × ℕ × ℕ |
    t.1 % 2 = 1 ∧ t.2.1 % 6 = 1 ∧ t.2.2 % 6 = 5 ∧
    6 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 24 * m + 8}

def B0 (m : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ |
    p.1 % 2 = 1 ∧ p.2 % 6 = 1 ∧
    6 * p.1 ^ 2 + p.2 ^ 2 + 1 = 24 * m + 8}

theorem memS {m x y z : ℕ} :
    (x, y, z) ∈ S m ↔ x * (x + 1) + y * (3 * y + 1) / 2 + z * (3 * z - 1) / 2 = m := Iff.rfl

theorem memB1 {m a b c : ℕ} :
    (a, b, c) ∈ B1 m ↔ a % 2 = 1 ∧ b % 6 = 1 ∧ c % 6 = 5 ∧ 6 * a ^ 2 + b ^ 2 + c ^ 2 = 24 * m + 8 :=
  Iff.rfl

theorem memB0 {m a b : ℕ} :
    (a, b) ∈ B0 m ↔ a % 2 = 1 ∧ b % 6 = 1 ∧ 6 * a ^ 2 + b ^ 2 + 1 = 24 * m + 8 := Iff.rfl

theorem dvd_y (y : ℕ) : 2 ∣ y * (3 * y + 1) := by
  rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

theorem dvd_w (w : ℕ) : 2 ∣ (w + 1) * (3 * w + 2) := by
  rcases Nat.even_or_odd w with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨(k + k + 1) * (3 * k + 1), by ring⟩
  · exact ⟨(k + 1) * (6 * k + 5), by ring⟩

theorem val_y (y : ℕ) : 24 * (y * (3 * y + 1) / 2) + 1 = (6 * y + 1) ^ 2 := by
  obtain ⟨a, ha⟩ := dvd_y y
  rw [ha, Nat.mul_div_cancel_left a (by norm_num : 0 < 2)]
  nlinarith [ha]

theorem val_z (w : ℕ) :
    24 * ((w + 1) * (3 * (w + 1) - 1) / 2) + 1 = (6 * (w + 1) - 1) ^ 2 := by
  have h1 : 3 * (w + 1) - 1 = 3 * w + 2 := by omega
  have h2 : 6 * (w + 1) - 1 = 6 * w + 5 := by omega
  rw [h1, h2]
  obtain ⟨b, hb⟩ := dvd_w w
  rw [hb, Nat.mul_div_cancel_left b (by norm_num : 0 < 2)]
  nlinarith [hb]

theorem val_C (z : ℕ) : 24 * (z * (3 * z - 1) / 2) + 1 = (C z) ^ 2 := by
  by_cases hz0 : z = 0
  · subst hz0
    first | rfl | simp [C] | norm_num [C]
  · obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
    have hC : C (w + 1) = 6 * (w + 1) - 1 := by
      unfold C
      exact if_neg (by omega)
    rw [hC]
    exact val_z w

theorem key (x y z : ℕ) :
    24 * (x * (x + 1) + y * (3 * y + 1) / 2 + z * (3 * z - 1) / 2) + 8 =
      6 * (2 * x + 1) ^ 2 + (6 * y + 1) ^ 2 + (C z) ^ 2 := by
  have hy := val_y y
  have hz := val_C z
  nlinarith [hy, hz]

theorem C_zero : C 0 = 1 := by
  first | rfl | simp [C]

theorem G_into (m : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ S m) : G t ∈ B1 m ∪ E '' B0 m := by
  obtain ⟨x, y, z⟩ := t
  rw [memS] at ht
  have hk := key x y z
  rw [ht] at hk
  by_cases hz : z = 0
  · subst hz
    right
    rw [C_zero, one_pow] at hk
    refine ⟨(2 * x + 1, 6 * y + 1), ?_, ?_⟩
    · rw [memB0]
      exact ⟨by omega, by omega, hk.symm⟩
    · show (2 * x + 1, 6 * y + 1, 1) = (2 * x + 1, 6 * y + 1, C 0)
      rw [C_zero]
  · left
    obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
    have hC : C (w + 1) = 6 * (w + 1) - 1 := by
      unfold C
      exact if_neg (by omega)
    rw [hC] at hk
    show (2 * x + 1, 6 * y + 1, C (w + 1)) ∈ B1 m
    rw [hC, memB1]
    exact ⟨by omega, by omega, by omega, hk.symm⟩

theorem G_onto (m : ℕ) (b : ℕ × ℕ × ℕ) (hb : b ∈ B1 m ∪ E '' B0 m) :
    ∃ t, t ∈ S m ∧ G t = b := by
  rcases hb with hb | ⟨⟨p1, p2⟩, hp, rfl⟩
  · obtain ⟨a, bb, c⟩ := b
    rw [memB1] at hb
    obtain ⟨ha, hbb, hc, heq⟩ := hb
    have hC : C (c / 6 + 1) = c := by
      unfold C
      rw [if_neg (by omega)]
      omega
    have e1 : 2 * (a / 2) + 1 = a := by omega
    have e2 : 6 * (bb / 6) + 1 = bb := by omega
    refine ⟨(a / 2, bb / 6, c / 6 + 1), ?_, ?_⟩
    · rw [memS]
      have hk := key (a / 2) (bb / 6) (c / 6 + 1)
      rw [hC, e1, e2, heq] at hk
      first | omega | linarith
    · show (2 * (a / 2) + 1, 6 * (bb / 6) + 1, C (c / 6 + 1)) = (a, bb, c)
      rw [e1, e2, hC]
  · rw [memB0] at hp
    obtain ⟨h1, h2, heq⟩ := hp
    have e1 : 2 * (p1 / 2) + 1 = p1 := by omega
    have e2 : 6 * (p2 / 6) + 1 = p2 := by omega
    refine ⟨(p1 / 2, p2 / 6, 0), ?_, ?_⟩
    · rw [memS]
      have hk := key (p1 / 2) (p2 / 6) 0
      rw [C_zero, one_pow, e1, e2, heq] at hk
      first | omega | linarith
    · show (2 * (p1 / 2) + 1, 6 * (p2 / 6) + 1, C 0) = (p1, p2, 1)
      rw [e1, e2, C_zero]

theorem G_inj : Function.Injective G := by
  rintro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ h
  have h1 : 2 * x1 + 1 = 2 * x2 + 1 := congrArg (fun q => q.1) h
  have h2 : 6 * y1 + 1 = 6 * y2 + 1 := congrArg (fun q => q.2.1) h
  have h3 : C z1 = C z2 := congrArg (fun q => q.2.2) h
  have hz : z1 = z2 := by
    unfold C at h3
    split_ifs at h3 <;> omega
  have hx : x1 = x2 := by omega
  have hy : y1 = y2 := by omega
  rw [hx, hy, hz]

theorem E_inj : Function.Injective E := by
  rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
  have h1 : a1 = a2 := congrArg (fun q => q.1) h
  have h2 : b1 = b2 := congrArg (fun q => q.2.1) h
  rw [h1, h2]

theorem box (m a b c : ℕ) (h : 6 * a ^ 2 + b ^ 2 + c ^ 2 = 24 * m + 8) :
    a < 24 * m + 9 ∧ b < 24 * m + 9 ∧ c < 24 * m + 9 := by
  have ha : a ≤ a ^ 2 := by
    first | (rw [sq]; exact Nat.le_mul_self a) | nlinarith [Nat.zero_le a]
  have hb : b ≤ b ^ 2 := by
    first | (rw [sq]; exact Nat.le_mul_self b) | nlinarith [Nat.zero_le b]
  have hc : c ≤ c ^ 2 := by
    first | (rw [sq]; exact Nat.le_mul_self c) | nlinarith [Nat.zero_le c]
  first | omega | (refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (b ^ 2), Nat.zero_le (c ^ 2), Nat.zero_le (a ^ 2)])

theorem box0 (m a b : ℕ) (h : 6 * a ^ 2 + b ^ 2 + 1 = 24 * m + 8) :
    a < 24 * m + 9 ∧ b < 24 * m + 9 := by
  have ha : a ≤ a ^ 2 := by
    first | (rw [sq]; exact Nat.le_mul_self a) | nlinarith [Nat.zero_le a]
  have hb : b ≤ b ^ 2 := by
    first | (rw [sq]; exact Nat.le_mul_self b) | nlinarith [Nat.zero_le b]
  first | omega | (refine ⟨?_, ?_⟩ <;> nlinarith [Nat.zero_le (b ^ 2), Nat.zero_le (a ^ 2)])

theorem fin1 (m : ℕ) : (B1 m).Finite := by
  apply Set.Finite.subset (Finset.range (24 * m + 9) ×ˢ Finset.range (24 * m + 9) ×ˢ
    Finset.range (24 * m + 9) : Finset (ℕ × ℕ × ℕ)).finite_toSet
  rintro ⟨a, b, c⟩ h
  rw [memB1] at h
  obtain ⟨h1, h2, h3⟩ := box m a b c h.2.2.2
  first
    | (simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
       exact ⟨h1, h2, h3⟩)
    | simp [h1, h2, h3]

theorem fin0 (m : ℕ) : (B0 m).Finite := by
  apply Set.Finite.subset (Finset.range (24 * m + 9) ×ˢ Finset.range (24 * m + 9) :
    Finset (ℕ × ℕ)).finite_toSet
  rintro ⟨a, b⟩ h
  rw [memB0] at h
  obtain ⟨h1, h2⟩ := box0 m a b h.2.2
  first
    | (simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
       exact ⟨h1, h2⟩)
    | simp [h1, h2]

theorem disj (m : ℕ) : Disjoint (B1 m) (E '' B0 m) := by
  rw [Set.disjoint_left]
  rintro ⟨a, b, c⟩ h1 ⟨p, _, he⟩
  rw [memB1] at h1
  obtain ⟨_, _, h3, _⟩ := h1
  have hc : (1 : ℕ) = c := congrArg (fun q => q.2.2) he
  omega

theorem main_eq (m : ℕ) : ways m = (B1 m).ncard + (B0 m).ncard := by
  have h1 : ways m = (S m).ncard := rfl
  have h2 : (S m).ncard = (B1 m ∪ E '' B0 m).ncard :=
    Set.ncard_congr (fun t _ => G t) (fun t ht => G_into m t ht)
      (fun _ _ _ _ h => G_inj h)
      (fun b hb => by
        obtain ⟨t, ht, he⟩ := G_onto m b hb
        exact ⟨t, ht, he⟩)
  have h3 : (B1 m ∪ E '' B0 m).ncard = (B1 m).ncard + (E '' B0 m).ncard :=
    Set.ncard_union_eq (disj m) (fin1 m) ((fin0 m).image E)
  have h4 : (E '' B0 m).ncard = (B0 m).ncard := Set.ncard_image_of_injective _ E_inj
  rw [h1, h2, h3, h4]

end OMA.A254595R1H2R2H1

theorem OMA.solution : OMA.R_oeis_a254595_R1_H2_R2.H1 := by
  intro m
  exact OMA.A254595R1H2R2H1.main_eq m
