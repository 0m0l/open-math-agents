import OMAStatements.S_mo_80285
import Mathlib

/-!
Write B t for the multiples of t.1 in Ioc L U that are at most t.2. A number x of Ioc L U is good
exactly when it lies in no B t with t in E: coprimality with 2p means 2 and p do not divide x, and
for d dividing x (d > 0 since x > 0), p^(a-b) < x/d means x is not at most d * p^(a-b).
So the count is (U - L) minus the card of the union, given by inclusion-exclusion. The intersection
of the B t over T is the set of multiples of m = lcm in Ioc L H, of card H/m - L/m.
-/

open Finset in
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_80285.main := by
  intro p a hp L U E
  let B : ℕ × ℕ → Finset ℕ := fun t => (Ioc L U).filter (fun x => t.1 ∣ x ∧ x ≤ t.2)
  have key : ∀ x d q : ℕ, 0 < x → d ∣ x → (q < x / d ↔ ¬ x ≤ d * q) := by
    intro x d q hx hd
    obtain ⟨c, rfl⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    rw [Nat.mul_div_cancel_left c hd0, not_le]
    constructor <;> intro h <;> nlinarith
  have hgood : ((Ioc L U).filter fun x => x.Coprime (2 * p) ∧
      ∀ b d : ℕ, 1 < b → b < a - 1 → d ∣ x → d < p ^ b → p ^ (a - b) < x / d) =
      Ioc L U \ E.biUnion B := by
    ext x
    simp only [mem_filter, mem_sdiff, mem_biUnion, B]
    constructor
    · rintro ⟨hx, hcop, hall⟩
      refine ⟨hx, ?_⟩
      rintro ⟨t, ht, -, hdx, hxt⟩
      have hx0 : 0 < x := Nat.zero_lt_of_lt (mem_Ioc.1 hx).1
      simp only [E, OMA.S_mo_80285.exclusions, mem_insert, mem_biUnion, mem_image, mem_Ioo] at ht
      rcases ht with rfl | rfl | ⟨b, ⟨hb1, hb2⟩, d, ⟨-, hd1⟩, rfl⟩
      · have h2 := Nat.dvd_gcd hdx (dvd_mul_right 2 p)
        rw [Nat.Coprime.gcd_eq_one hcop] at h2
        exact Nat.prime_two.not_dvd_one h2
      · have h2 := Nat.dvd_gcd hdx (dvd_mul_left p 2)
        rw [Nat.Coprime.gcd_eq_one hcop] at h2
        exact hp.not_dvd_one h2
      · exact (key x d _ hx0 hdx).1 (hall b d hb1 hb2 hdx hd1) hxt
    · rintro ⟨hx, hno⟩
      have hx0 : 0 < x := Nat.zero_lt_of_lt (mem_Ioc.1 hx).1
      have hxU : x ≤ U := (mem_Ioc.1 hx).2
      refine ⟨hx, Nat.Coprime.mul_right ?_ ?_, ?_⟩
      · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        exact fun h => hno ⟨(2, U), mem_insert_self _ _, hx, h, hxU⟩
      · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
        exact fun h => hno ⟨(p, U), mem_insert_of_mem (mem_insert_self _ _), hx, h, hxU⟩
      · intro b d hb1 hb2 hdx hd1
        rw [key x d _ hx0 hdx]
        exact fun hle => hno ⟨(d, d * p ^ (a - b)), mem_insert_of_mem (mem_insert_of_mem
          (mem_biUnion.2 ⟨b, mem_Ioo.2 ⟨hb1, hb2⟩,
            mem_image.2 ⟨d, mem_Ioo.2 ⟨Nat.pos_of_dvd_of_pos hdx hx0, hd1⟩, rfl⟩⟩)), hx, hdx, hle⟩
  have cnt : ∀ L H m : ℕ, #((Ioc L H).filter (fun x => m ∣ x)) = H / m - L / m := by
    intro L H m
    rcases le_total L H with hLH | hHL
    · have hsub : (Ioc 0 L).filter (fun x => m ∣ x) ⊆ (Ioc 0 H).filter (fun x => m ∣ x) :=
        filter_subset_filter _ (Ioc_subset_Ioc_right hLH)
      have esd : (Ioc 0 H).filter (fun x => m ∣ x) \ (Ioc 0 L).filter (fun x => m ∣ x) =
          (Ioc L H).filter (fun x => m ∣ x) := by
        ext x
        simp only [mem_sdiff, mem_filter, mem_Ioc]
        constructor
        · rintro ⟨⟨⟨h0, hH⟩, hd⟩, hn⟩
          exact ⟨⟨not_le.1 (fun hle => hn ⟨⟨h0, hle⟩, hd⟩), hH⟩, hd⟩
        · rintro ⟨⟨hL, hH⟩, hd⟩
          exact ⟨⟨⟨Nat.zero_lt_of_lt hL, hH⟩, hd⟩, fun h => absurd h.1.2 (not_le.2 hL)⟩
      have h1 := card_sdiff_add_card_eq_card hsub
      rw [esd, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at h1
      omega
    · rw [Ioc_eq_empty_of_le hHL, filter_empty, card_empty]
      have : H / m ≤ L / m := Nat.div_le_div_right hHL
      omega
  have hT : ∀ (S : Finset (ℕ × ℕ)) (hS : S.Nonempty), #(S.inf' hS B) =
      S.inf' hS (fun t => min U t.2) / S.lcm Prod.fst - L / S.lcm Prod.fst := by
    intro S hS
    have e : S.inf' hS B =
        (Ioc L (S.inf' hS (fun t => min U t.2))).filter (fun x => S.lcm Prod.fst ∣ x) := by
      ext x
      obtain ⟨t0, ht0⟩ := id hS
      simp only [Finset.mem_inf', B, mem_filter, mem_Ioc, Finset.le_inf'_iff, Finset.lcm_dvd_iff,
        le_min_iff]
      constructor
      · intro h
        exact ⟨⟨(h t0 ht0).1.1, fun t ht => ⟨(h t ht).1.2, (h t ht).2.2⟩⟩, fun t ht => (h t ht).2.1⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩ t ht
        exact ⟨⟨h1, (h2 t ht).1⟩, h3 t ht, (h2 t ht).2⟩
    rw [e, cnt]
  have hsub : E.biUnion B ⊆ Ioc L U := biUnion_subset.2 (fun t _ => filter_subset _ _)
  have hcard := card_sdiff_add_card_eq_card hsub
  rw [Nat.card_Ioc] at hcard
  rw [hgood, ← hcard, Nat.cast_add, inclusion_exclusion_card_biUnion E B, add_sub_assoc,
    left_eq_add, sub_eq_zero]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  dsimp only
  rw [hT]
