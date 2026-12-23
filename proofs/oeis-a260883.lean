import OMAStatements.S_oeis_a260883
import Mathlib
open Finset Nat Fin Function

/-!
Proof of Petros Hadjicostas's conjecture on OEIS A260883 (m >= 1).

An ordered m-shape set partition into k blocks is a block-label map `g : Fin (m*n) → Fin k`.
Group these maps by the vector `t : Fin k → Fin n` with block i of size m*(t i + 1); for each
`t` the maps are counted by the multinomial coefficient of the block sizes (`count_fib`:
functions with prescribed fiber sizes, by induction on the domain and Pascal's rule for
multinomials). Then group the vectors `t` by their type `a` (how often each part occurs):
the multinomial of the block sizes only depends on `a`, and the number of `t` of type `a` is
again a multinomial coefficient, multinomial(a_1 + ... + a_n, [a_1, ..., a_n]).
-/

namespace A260883Proof

open Finset OMA.S_oeis_a260883

/-- Size of the fiber of `g` over `b`. -/
def fib {α β : Type*} [Fintype α] [DecidableEq β] (g : α → β) (b : β) : ℕ :=
  (univ.filter fun x => g x = b).card

theorem sum_fib {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (g : α → β) :
    ∑ b, fib g b = Fintype.card α := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := g) (t := univ)
    (fun _ _ => mem_univ _)]
  rfl

theorem sum_comp_fib {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (g : α → β)
    (F : β → ℕ) : ∑ i, F (g i) = ∑ j, fib g j * F j := by
  rw [← sum_fiberwise' univ g F]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const, smul_eq_mul]
  rfl

theorem prod_comp_fib {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (g : α → β)
    (F : β → ℕ) : ∏ i, F (g i) = ∏ j, F j ^ fib g j := by
  rw [← prod_fiberwise' univ g F]
  refine prod_congr rfl fun j _ => ?_
  rw [Finset.prod_const]
  rfl

theorem fib_cons {N : ℕ} {β : Type*} [DecidableEq β] (b : β) (g : Fin N → β) (c : β) :
    fib (cons b g : Fin (N + 1) → β) c = fib g c + if b = c then 1 else 0 := by
  unfold fib
  rw [card_filter, card_filter, sum_univ_succ]
  simp only [cons_zero, cons_succ]
  ring

theorem card_split {N : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (Q : (Fin (N + 1) → β) → Prop) [DecidablePred Q] :
    (univ.filter Q).card = ∑ b, (univ.filter fun g' : Fin N → β =>
      Q (cons b g' : Fin (N + 1) → β)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun b _ => ?_
  refine card_nbij' (fun g => tail g) (fun g' => (cons b g' : Fin (N + 1) → β))
    ?_ ?_ ?_ ?_
  · intro g hg
    rw [mem_coe, mem_filter, mem_filter] at hg
    rw [mem_coe, mem_filter]
    obtain ⟨⟨_, hQ⟩, h0⟩ := hg
    refine ⟨mem_univ _, ?_⟩
    rw [← h0, cons_self_tail]
    exact hQ
  · intro g' hg'
    rw [mem_coe, mem_filter] at hg'
    rw [mem_coe, mem_filter, mem_filter]
    exact ⟨⟨mem_univ _, hg'.2⟩, cons_zero _ _⟩
  · intro g hg
    rw [mem_coe, mem_filter] at hg
    show (cons b (tail g) : Fin (N + 1) → β) = g
    rw [← hg.2]
    exact cons_self_tail g
  · intro g' _
    exact tail_cons _ _

theorem pascal {β : Type*} [Fintype β] [DecidableEq β] (s : β → ℕ) (N : ℕ)
    (hs : ∑ b, s b = N + 1) :
    ∑ b, (if s b = 0 then 0 else
      multinomial univ (update s b (s b - 1))) = multinomial univ s := by
  have hpos : 0 < ∏ b, (s b).factorial := prod_pos fun b _ => factorial_pos _
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [Nat.multinomial_spec, hs, Finset.mul_sum]
  have key : ∀ b, (∏ c, (s c).factorial) * (if s b = 0 then 0 else
      multinomial univ (update s b (s b - 1))) = s b * N.factorial := by
    intro b
    split_ifs with hb
    · rw [hb]; simp
    · have hprod : ∏ c, (s c).factorial =
          s b * ∏ c, (update s b (s b - 1) c).factorial := by
        have e1 := prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ b)
          (fun c => (s c).factorial)
        have e2 := prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ b)
          (fun c => (update s b (s b - 1) c).factorial)
        have hrest : ∏ c ∈ univ \ {b}, (update s b (s b - 1) c).factorial =
            ∏ c ∈ univ \ {b}, (s c).factorial :=
          prod_congr rfl fun c hc => by
            rw [update_of_ne (by simpa using hc)]
        rw [e1, e2, hrest, update_self, ← mul_assoc, mul_factorial_pred hb]
      rw [hprod, mul_assoc, multinomial_spec]
      congr 2
      rw [sum_update_of_mem (mem_univ b)]
      have := sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ b) s
      omega
  rw [sum_congr rfl fun b _ => key b, ← sum_mul, hs, factorial_succ]

/-- Functions with prescribed fiber sizes are counted by the multinomial coefficient. -/
theorem count_fib {β : Type*} [Fintype β] [DecidableEq β] :
    ∀ (N : ℕ) (s : β → ℕ), ∑ b, s b = N →
      (univ.filter fun g : Fin N → β => ∀ b, fib g b = s b).card = multinomial univ s
  | 0, s, hs => by
    have h0 : ∀ b, s b = 0 := fun b => (sum_eq_zero_iff.mp hs) b (mem_univ b)
    have : (univ.filter fun g : Fin 0 → β => ∀ b, fib g b = s b) = univ := by
      ext g
      simp [fib, h0]
    rw [this, Finset.card_univ]
    simp [multinomial, h0]
  | N + 1, s, hs => by
    rw [card_split]
    have key : ∀ b, (univ.filter fun g' : Fin N → β =>
        ∀ c, fib (cons b g' : Fin (N + 1) → β) c = s c).card
        = if s b = 0 then 0 else multinomial univ (update s b (s b - 1)) := by
      intro b
      split_ifs with hb
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g' _ h
        have := h b
        rw [fib_cons, if_pos rfl, hb] at this
        omega
      · rw [← count_fib N (update s b (s b - 1)) ?_]
        · congr 1
          ext g'
          simp only [mem_filter, mem_univ, true_and]
          refine forall_congr' fun c => ?_
          rw [fib_cons]
          by_cases hc : b = c
          · subst hc
            simp only [if_true, update_self]
            omega
          · simp [hc, update_of_ne (Ne.symm hc)]
        · rw [sum_update_of_mem (mem_univ b)]
          have := sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ b) s
          omega
    rw [sum_congr rfl fun b _ => key b]
    exact pascal s N hs

/-- The type of `t`: how often each value is taken. -/
def typ {k n : ℕ} (t : Fin k → Fin n) : Fin n → ℕ := fun j => fib t j

/-- The first multinomial of the conjecture. -/
def V (m n : ℕ) (a : Fin n → ℕ) : ℕ :=
  multinomial (univ : Finset (Σ j : Fin n, Fin (a j))) (fun x => m * (x.1.val + 1))

theorem V_typ (m : ℕ) {k n : ℕ} (t : Fin k → Fin n) :
    multinomial univ (fun i => m * ((t i).val + 1)) = V m n (typ t) := by
  unfold multinomial V
  have h1 : ∑ i, m * ((t i).val + 1) = ∑ x : (Σ j : Fin n, Fin (typ t j)), m * (x.1.val + 1) := by
    rw [sum_comp_fib t (fun j : Fin n => m * (j.val + 1)), Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    show fib t j * (m * (j.val + 1)) = ∑ _y : Fin (typ t j), m * (j.val + 1)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rfl
  have h2 : ∏ i, (m * ((t i).val + 1)).factorial =
      ∏ x : (Σ j : Fin n, Fin (typ t j)), (m * (x.1.val + 1)).factorial := by
    rw [prod_comp_fib t (fun j : Fin n => (m * (j.val + 1)).factorial), Fintype.prod_sigma]
    refine prod_congr rfl fun j _ => ?_
    show (m * (j.val + 1)).factorial ^ fib t j =
      ∏ _y : Fin (typ t j), (m * (j.val + 1)).factorial
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [h1, h2]
  rfl

theorem sumM (m : ℕ) {k n : ℕ} (t : Fin k → Fin n) :
    ∑ i, m * ((t i).val + 1) = m * ∑ j, (j.val + 1) * typ t j := by
  rw [sum_comp_fib t (fun j : Fin n => m * (j.val + 1)), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [typ]
  ring

theorem card_orderedShape (m n : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    (orderedShape m n k).card = ∑ t : Fin k → Fin n,
      if ∑ j, (j.val + 1) * typ t j = n then V m n (typ t) else 0 := by
  have hset : orderedShape m n k = univ.biUnion (fun t : Fin k → Fin n =>
      univ.filter fun g : Fin (m * n) → Fin k => ∀ i, fib g i = m * ((t i).val + 1)) := by
    ext g
    simp only [orderedShape, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro h
      have hb : ∀ i, ∃ c : Fin n, fib g i = m * (c.val + 1) := by
        intro i
        obtain ⟨hpos, ⟨d, hd⟩⟩ := h i
        have hle : fib g i ≤ m * n := by
          calc fib g i ≤ (univ : Finset (Fin (m * n))).card := card_filter_le _ _
            _ = m * n := by simp
        have hd' : fib g i = m * d := hd
        have hpos' : 0 < fib g i := hpos
        have hd1 : 1 ≤ d := by
          rcases Nat.eq_zero_or_pos d with h0 | h0
          · rw [h0, mul_zero] at hd'
            omega
          · omega
        have hdn : d ≤ n := by
          rw [hd'] at hle
          exact le_of_mul_le_mul_left hle (by omega)
        exact ⟨⟨d - 1, by omega⟩, by rw [hd']; congr 1; simp; omega⟩
      choose t ht using hb
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩ i
      have := ht i
      simp only [fib] at this
      rw [this]
      exact ⟨by positivity, dvd_mul_right _ _⟩
  rw [hset, card_biUnion]
  · refine sum_congr rfl fun t _ => ?_
    split_ifs with hsum
    · have hc := count_fib (m * n) (fun i => m * ((t i).val + 1)) (by rw [sumM, hsum])
      convert hc.trans (V_typ m t) using 3
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _ hg
      apply hsum
      have hN := sum_fib g
      rw [Fintype.card_fin, sum_congr rfl fun i _ => hg i, sumM] at hN
      exact Nat.eq_of_mul_eq_mul_left (by omega) hN
  · intro t _ t' _ hne
    simp only [onFun]
    rw [disjoint_filter]
    intro g _ hg hg'
    apply hne
    funext i
    have := (hg i).symm.trans (hg' i)
    have := Nat.eq_of_mul_eq_mul_left (by omega) this
    exact Fin.ext (by omega)

theorem typ_mem {k n : ℕ} (t : Fin k → Fin n) (h : ∑ j, (j.val + 1) * typ t j = n) :
    typ t ∈ (P n).filter fun a => ∑ j, a j = k := by
  simp only [P, mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨⟨fun j => ?_, h⟩, ?_⟩
  · have : (j.val + 1) * typ t j ≤ n :=
      calc (j.val + 1) * typ t j ≤ ∑ j, (j.val + 1) * typ t j :=
            single_le_sum (f := fun j : Fin n => (j.val + 1) * typ t j)
              (fun _ _ => zero_le _) (mem_univ j)
        _ = n := h
    nlinarith
  · have := sum_fib t
    simpa [typ] using this

theorem per_k (m n : ℕ) (k : ℕ) : (∑ t : Fin k → Fin n,
      if ∑ j, (j.val + 1) * typ t j = n then V m n (typ t) else 0) = ∑ a ∈ (P n).filter (fun a => ∑ j, a j = k),
      multinomial (univ : Finset (Σ j : Fin n, Fin (a j)))
          (fun x => m * (x.1.val + 1)) *
        Nat.multinomial Finset.univ a := by
  rw [← sum_filter]
  have hmaps2 : ∀ t ∈ (univ.filter fun t : Fin k → Fin n => ∑ j, (j.val + 1) * typ t j = n),
      typ t ∈ (P n).filter fun a => ∑ j, a j = k := fun t ht => typ_mem t (mem_filter.mp ht).2
  rw [← sum_fiberwise_of_maps_to' hmaps2 (V m n)]
  refine sum_congr rfl fun a ha => ?_
  have hak : ∑ j, a j = k := (mem_filter.mp ha).2
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  unfold V
  congr 1
  rw [← count_fib k a hak]
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, rfl⟩ b
    rfl
  · intro h
    have ht : typ t = a := funext h
    refine ⟨?_, ht⟩
    rw [ht]
    exact (mem_filter.mp (mem_filter.mp ha).1).2

theorem solution : ∀ m n : ℕ, 1 ≤ m →
    A m n = ∑ a ∈ P n,
      multinomial (univ : Finset (Σ j : Fin n, Fin (a j)))
          (fun x => m * (x.1.val + 1)) *
        multinomial univ a := by
  intro m n hm
  have hm0 : m ≠ 0 := by omega
  simp only [A, if_neg hm0]
  rw [sum_congr rfl fun k _ => card_orderedShape m n hm k]
  have hmaps : ∀ a ∈ P n, (fun a : Fin n → ℕ => ∑ j, a j) a ∈ range (n + 1) := by
    intro a ha
    simp only [P, mem_filter] at ha
    simp only [mem_range]
    have : ∑ j, a j ≤ ∑ j : Fin n, (j.val + 1) * a j :=
      Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k _ => ?_
  exact per_k m n k

end A260883Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a260883.main := A260883Proof.solution
