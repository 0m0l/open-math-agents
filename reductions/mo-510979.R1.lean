import OMAStatements.S_mo_510979
import Mathlib

/-!
# Multiplicative reduction for optimal token trades

Each swap adds at most two new box/token visits, so the counting bound holds for
every size. For odd sizes at least five, strong induction and product closure
reduce attainability to primes, three times a prime, and twenty-seven.

Credit: @saphitv
-/

namespace OMA.R_mo_510979_R1

open OMA.S_mo_510979

private theorem lower_bound {n : ℕ} (w : List (Fin n × Fin n)) (hw : Complete w) :
    n.choose 2 ≤ w.length := by
  classical
  let arrivals (state : Fin n → Fin n) (w : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
    w.foldr (fun p cont st =>
      let next := fun j => st (Equiv.swap p.1 p.2 j)
      (p.1, next p.1) :: (p.2, next p.2) :: cont next) (fun _ => []) state
  have length_arrivals (state : Fin n → Fin n) (w : List (Fin n × Fin n)) :
      (arrivals state w).length = 2 * w.length := by
    induction w generalizing state with
    | nil => simp [arrivals]
    | cons p w ih =>
      change (arrivals (fun j => state (Equiv.swap p.1 p.2 j)) w).length + 1 + 1 = 2 * (w.length + 1)
      rw [ih (fun j => state (Equiv.swap p.1 p.2 j))]
      omega

  have visit_recorded (state : Fin n → Fin n) (w : List (Fin n × Fin n))
      (t : ℕ) (i : Fin n) :
      let tok := ((w.take t).foldl (fun s p j => s (Equiv.swap p.1 p.2 j)) state) i
      tok = state i ∨ (i, tok) ∈ arrivals state w := by
    induction w generalizing t state with
    | nil => simp
    | cons p w ih =>
      cases t with
      | zero => simp
      | succ t =>
        let next := fun j => state (Equiv.swap p.1 p.2 j)
        dsimp only [List.take_succ_cons, List.foldl_cons]
        change _ = state i ∨ (_, _) ∈ (p.1, next p.1) :: (p.2, next p.2) :: arrivals next w
        rcases ih next t with h | h
        · rw [h]
          by_cases h₁ : i = p.1
          · right
            simp [h₁]
          by_cases h₂ : i = p.2
          · right
            simp [h₂]
          · left
            simp [next, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
        · right
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

  let diagonal := (Finset.univ : Finset (Fin n)).image (fun i => (i, i))
  have cover : (Finset.univ : Finset (Fin n × Fin n)) ⊆ diagonal ∪ (arrivals id w).toFinset := by
    rintro ⟨i, j⟩ _
    obtain ⟨t, ht⟩ := hw.2 i j
    rcases visit_recorded id w t.val i with h | h
    · change tokenAt w t.val i = i at h
      rw [← ht, h]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · change (i, tokenAt w t.val i) ∈ arrivals id w at h
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr (ht ▸ h))
  have bound : n * n ≤ n + 2 * w.length := by
    calc
      n * n = (Finset.univ : Finset (Fin n × Fin n)).card := by simp
      _ ≤ _ := Finset.card_le_card cover
      _ ≤ diagonal.card + (arrivals id w).toFinset.card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card + (arrivals id w).length :=
        Nat.add_le_add Finset.card_image_le (List.toFinset_card_le _)
      _ = n + 2 * w.length := by simp [length_arrivals]
  rw [Nat.choose_two_right, Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

private theorem odd_size {n : ℕ} (h : Odd n) (hn : 2 ≤ n) : n = 3 ∨ 5 ≤ n := by
  obtain ⟨k,hk⟩ := h
  omega

private theorem split_composite {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (hp : ¬ n.Prime) :
    (∃ a b : ℕ, 5 ≤ a ∧ Odd a ∧ 5 ≤ b ∧ Odd b ∧ n = a*b) ∨
    (∃ k : ℕ, 3 ≤ k ∧ Odd k ∧ n = 3*k) := by
  obtain ⟨a, pa, b, rfl⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
  have hb : 2 ≤ b := by
    by_contra! e
    interval_cases b <;> simp_all
  obtain ⟨oa,ob⟩ := Nat.odd_mul.mp ho
  rcases odd_size oa pa.two_le with rfl | ha
  · exact Or.inr ⟨b, by rcases odd_size ob hb with h | h <;> omega, ob, rfl⟩
  rcases odd_size ob hb with rfl | hb'
  · exact Or.inr ⟨a, by omega, oa, Nat.mul_comm ..⟩
  · exact Or.inl ⟨a,b,ha,oa,hb',ob,rfl⟩

private theorem seeds_or_product {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    (n.Prime ∨ (∃ p : ℕ, p.Prime ∧ n = 3*p) ∨ n = 27) ∨
    (∃ a b : ℕ, 5 ≤ a ∧ Odd a ∧ 5 ≤ b ∧ Odd b ∧ n = a*b) := by
  by_cases hp : n.Prime
  · exact Or.inl (Or.inl hp)
  obtain h | ⟨k,hk,ok,rfl⟩ := split_composite (by omega) ho hp
  · exact Or.inr h
  by_cases pk : k.Prime
  · exact Or.inl (Or.inr (Or.inl ⟨k,pk,rfl⟩))
  obtain ⟨a,b,ha,oa,hb,ob,rfl⟩ | ⟨t,ht,ot,rfl⟩ := split_composite (by omega) ok pk
  · exact Or.inr ⟨3*a,b,by omega,(by decide : Odd 3).mul oa,hb,ob,(Nat.mul_assoc ..).symm⟩
  rcases odd_size ot (by omega) with rfl | ht'
  · exact Or.inl (Or.inr (Or.inr rfl))
  · exact Or.inr ⟨9,t,by decide,by decide,ht',ot,by omega⟩

/-- Construct schedules at the odd sizes that have no factorization into two sizes ≥ 5. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 5 ≤ n →
    (n.Prime ∨ (∃ p : ℕ, p.Prime ∧ n = 3*p) ∨ n = 27) →
    ∃ w : List (Fin n × Fin n), w.length = n.choose 2 ∧ Complete w

/-- Combine optimal schedules on two alphabets into an optimal schedule on their product. -/
def H2 : Prop :=
  ∀ m n : ℕ,
    (∃ u : List (Fin m × Fin m), u.length = m.choose 2 ∧ Complete u) →
    (∃ v : List (Fin n × Fin n), v.length = n.choose 2 ∧ Complete v) →
    ∃ w : List (Fin (m*n) × Fin (m*n)), w.length = (m*n).choose 2 ∧ Complete w

theorem main : H1 → H2 → type_of% @OMA.S_mo_510979.main := by
  intro seeds combine
  have attain (n : ℕ) (ho : Odd n) (hn : 5 ≤ n) :
      ∃ w : List (Fin n × Fin n), w.length = n.choose 2 ∧ Complete w := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases seeds_or_product hn ho with seed | ⟨a,b,ha,oa,hb,ob,rfl⟩
      · exact seeds n ho hn seed
      · exact combine a b (ih a (by nlinarith) oa ha) (ih b (by nlinarith) ob hb)
  intro n ho hn
  refine ⟨attain n ho hn, ?_⟩
  rintro k ⟨w,rfl,hw⟩
  exact lower_bound w hw

end OMA.R_mo_510979_R1
