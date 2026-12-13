import OMAReductions.R_oeis_a391791_R1

-- Reduction oeis-a391791.R1.H1.R1 of step oeis-a391791.R1.H1
-- Credit: @Inous2018

open OMA.S_oeis_a391791

namespace OMA.R_oeis_a391791_R1_H1_R1

private lemma finset_sup_add_const {α : Type*} (S : Finset α) (hne : S.Nonempty) (c : ℕ) (f : α → ℕ) :
    S.sup (fun s => c + f s) = c + S.sup f := by
  apply le_antisymm
  · refine Finset.sup_le fun s hs => Nat.add_le_add_left (Finset.le_sup hs) c
  · obtain ⟨s, hs⟩ := hne
    have h1 : c ≤ S.sup (fun s => c + f s) :=
      le_trans (Nat.le_add_right c (f s)) (Finset.le_sup (f := fun s => c + f s) hs)
    have hsub : S.sup f ≤ S.sup (fun s => c + f s) - c := by
      refine Finset.sup_le fun t ht => ?_
      have ht' : c + f t ≤ S.sup (fun s => c + f s) := Finset.le_sup (f := fun s => c + f s) ht
      omega
    omega

lemma U_comm : ∀ (k : ℕ) (S : Finset ℕ) (x y : ℕ), U k S x y = U k S y x
  | 0, _, x, y => Nat.max_comm x y
  | k + 1, S, x, y => by
      simp only [U]
      have h1 : S.sup (fun c => U k (S.erase c) (x + c) y) =
                S.sup (fun c => U k (S.erase c) y (x + c)) :=
        Finset.sup_congr rfl fun c _ => U_comm k _ _ _
      have h2 : S.sup (fun c => U k (S.erase c) x (y + c)) =
                S.sup (fun c => U k (S.erase c) (y + c) x) :=
        Finset.sup_congr rfl fun c _ => U_comm k _ _ _
      rw [h1, h2, Nat.add_comm]

lemma U_add : ∀ (k : ℕ) (S : Finset ℕ) (x y a : ℕ), S.card = k →
    U k S (x + a) (y + a) = 2 ^ k * a + U k S x y
  | 0, _, x, y, a, _ => by
      simp only [U, Nat.pow_zero, Nat.one_mul]
      omega
  | k + 1, S, x, y, a, hS => by
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      simp only [U]
      have h1 : S.sup (fun c => U k (S.erase c) (x + a + c) (y + a)) =
                2 ^ k * a + S.sup (fun c => U k (S.erase c) (x + c) y) := by
        calc S.sup (fun c => U k (S.erase c) (x + a + c) (y + a))
            = S.sup (fun c => 2 ^ k * a + U k (S.erase c) (x + c) y) := by
              refine Finset.sup_congr rfl fun c hc => ?_
              have hcard : (S.erase c).card = k := by
                rw [Finset.card_erase_of_mem hc, hS]; omega
              rw [show x + a + c = (x + c) + a by omega]
              exact U_add k (S.erase c) (x + c) y a hcard
          _ = 2 ^ k * a + S.sup (fun c => U k (S.erase c) (x + c) y) :=
              finset_sup_add_const S hne _ _
      have h2 : S.sup (fun c => U k (S.erase c) (x + a) (y + a + c)) =
                2 ^ k * a + S.sup (fun c => U k (S.erase c) x (y + c)) := by
        calc S.sup (fun c => U k (S.erase c) (x + a) (y + a + c))
            = S.sup (fun c => 2 ^ k * a + U k (S.erase c) x (y + c)) := by
              refine Finset.sup_congr rfl fun c hc => ?_
              have hcard : (S.erase c).card = k := by
                rw [Finset.card_erase_of_mem hc, hS]; omega
              rw [show y + a + c = (y + c) + a by omega]
              exact U_add k (S.erase c) x (y + c) a hcard
          _ = 2 ^ k * a + S.sup (fun c => U k (S.erase c) x (y + c)) :=
              finset_sup_add_const S hne _ _
      rw [h1, h2, pow_succ', Nat.mul_assoc]
      omega

lemma U_norm (k : ℕ) (S : Finset ℕ) (x y : ℕ) (hS : S.card = k) :
    U k S x y = 2 ^ k * min x y + U k S (max x y - min x y) 0 := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    have h := U_add k S 0 (y - x) x hS
    rw [Nat.zero_add, Nat.sub_add_cancel hxy] at h
    rw [h, U_comm]
  · rw [min_eq_right hyx, max_eq_left hyx]
    have h := U_add k S (x - y) 0 y hS
    rw [Nat.zero_add, Nat.sub_add_cancel hyx] at h
    exact h

lemma U_dom : ∀ (k : ℕ) (S : Finset ℕ) (x y a : ℕ), S.card = k → y + S.sum id ≤ x →
    U k S (x + a) y = 2 ^ k * a + U k S x y
  | 0, S, x, y, a, hS, hdom => by
      have h0 : S = ∅ := Finset.card_eq_zero.mp hS
      subst h0
      simp only [Finset.sum_empty] at hdom
      simp only [U, Nat.pow_zero, Nat.one_mul]
      omega
  | k + 1, S, x, y, a, hS, hdom => by
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      simp only [U]
      have h1 : S.sup (fun c => U k (S.erase c) (x + a + c) y) =
                2 ^ k * a + S.sup (fun c => U k (S.erase c) (x + c) y) := by
        calc S.sup (fun c => U k (S.erase c) (x + a + c) y)
            = S.sup (fun c => 2 ^ k * a + U k (S.erase c) (x + c) y) := by
              refine Finset.sup_congr rfl fun c hc => ?_
              have hcard : (S.erase c).card = k := by
                rw [Finset.card_erase_of_mem hc, hS]; omega
              have hsum : c + (S.erase c).sum id = S.sum id := Finset.add_sum_erase S id hc
              have hdom' : y + (S.erase c).sum id ≤ x + c := by omega
              rw [show x + a + c = (x + c) + a by omega]
              exact U_dom k (S.erase c) (x + c) y a hcard hdom'
          _ = 2 ^ k * a + S.sup (fun c => U k (S.erase c) (x + c) y) :=
              finset_sup_add_const S hne _ _
      have h2 : S.sup (fun c => U k (S.erase c) (x + a) (y + c)) =
                2 ^ k * a + S.sup (fun c => U k (S.erase c) x (y + c)) := by
        calc S.sup (fun c => U k (S.erase c) (x + a) (y + c))
            = S.sup (fun c => 2 ^ k * a + U k (S.erase c) x (y + c)) := by
              refine Finset.sup_congr rfl fun c hc => ?_
              have hcard : (S.erase c).card = k := by
                rw [Finset.card_erase_of_mem hc, hS]; omega
              have hsum : c + (S.erase c).sum id = S.sum id := Finset.add_sum_erase S id hc
              have hdom' : (y + c) + (S.erase c).sum id ≤ x := by omega
              exact U_dom k (S.erase c) x (y + c) a hcard hdom'
          _ = 2 ^ k * a + S.sup (fun c => U k (S.erase c) x (y + c)) :=
              finset_sup_add_const S hne _ _
      rw [h1, h2, pow_succ', Nat.mul_assoc]
      omega

lemma U_large (k : ℕ) (S : Finset ℕ) (d : ℕ) (hS : S.card = k) (hd : S.sum id ≤ d) :
    U k S d 0 = 2 ^ k * (d - S.sum id) + U k S (S.sum id) 0 := by
  have h := U_dom k S (S.sum id) 0 (d - S.sum id) hS (by omega)
  rwa [Nat.add_sub_of_le hd] at h

lemma U_bound : ∀ (k : ℕ) (S : Finset ℕ) (x y : ℕ), S.card = k →
    U k S x y ≤ 2 ^ k * (max x y + S.sum id)
  | 0, _, x, y, _ => by
      simp only [U, Nat.pow_zero, Nat.one_mul]
      omega
  | k + 1, S, x, y, hS => by
      simp only [U]
      have h1 : S.sup (fun c => U k (S.erase c) (x + c) y) ≤ 2 ^ k * (max x y + S.sum id) := by
        refine Finset.sup_le fun c hc => ?_
        have hcard : (S.erase c).card = k := by rw [Finset.card_erase_of_mem hc, hS]; omega
        have hsum : c + (S.erase c).sum id = S.sum id := Finset.add_sum_erase S id hc
        have hb := U_bound k (S.erase c) (x + c) y hcard
        have hm : max (x + c) y + (S.erase c).sum id ≤ max x y + S.sum id := by omega
        exact le_trans hb (Nat.mul_le_mul_left _ hm)
      have h2 : S.sup (fun c => U k (S.erase c) x (y + c)) ≤ 2 ^ k * (max x y + S.sum id) := by
        refine Finset.sup_le fun c hc => ?_
        have hcard : (S.erase c).card = k := by rw [Finset.card_erase_of_mem hc, hS]; omega
        have hsum : c + (S.erase c).sum id = S.sum id := Finset.add_sum_erase S id hc
        have hb := U_bound k (S.erase c) x (y + c) hcard
        have hm : max x (y + c) + (S.erase c).sum id ≤ max x y + S.sum id := by omega
        exact le_trans hb (Nat.mul_le_mul_left _ hm)
      rw [pow_succ', Nat.mul_assoc]
      omega

def H1 : Prop :=
  21819 ≤ U 9 ((Finset.Icc 1 10).erase 6) 6 0 ∧
  52204 ≤ U 10 ((Finset.Icc 1 11).erase 7) 7 0 ∧
  123190 ≤ U 11 ((Finset.Icc 1 12).erase 7) 7 0

def H2 : Prop :=
  ∀ c ∈ Finset.Icc 1 10, U 9 ((Finset.Icc 1 10).erase c) c 0 ≤ 21819

def H3 : Prop :=
  ∀ c ∈ Finset.Icc 1 11, U 10 ((Finset.Icc 1 11).erase c) c 0 ≤ 52204

def H4 : Prop :=
  ∀ c ∈ Finset.Icc 1 12, U 11 ((Finset.Icc 1 12).erase c) c 0 ≤ 123190

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a391791_R1.H1 := by
  intro ⟨h10_lo, h11_lo, h12_lo⟩ h10_hi h11_hi h12_hi n hn1 hn2 c hc
  interval_cases n
  · exact le_trans (h10_hi c hc) h10_lo
  · exact le_trans (h11_hi c hc) h11_lo
  · exact le_trans (h12_hi c hc) h12_lo

end OMA.R_oeis_a391791_R1_H1_R1
