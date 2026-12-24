import OMAStatements.S_oeis_a233332
import Mathlib
-- Credit: @pankajarm
open Finset

namespace A233Aux

def fb (b m : ℕ) : ℕ := (Finset.univ.filter fun c : Composition m =>
    c.blocks.all fun part => decide (part ≤ b)).card

lemma fb_full (b m : ℕ) (h : m ≤ b) : fb b m = 2 ^ (m - 1) := by
  unfold fb
  rw [Finset.filter_true_of_mem, Finset.card_univ, composition_card]
  intro c _
  simp only [List.all_eq_true, decide_eq_true_eq]
  intro x hx
  exact (c.blocks_le hx).trans h

lemma fb_zero (b : ℕ) : fb b 0 = 1 := by
  rw [fb_full b 0 (Nat.zero_le _)]; rfl

lemma comp_cons (c : Composition (m+1)) : c.blocks = c.blocks.headI :: c.blocks.tail := by
  rcases h : c.blocks with _ | ⟨x, l⟩
  · have := c.blocks_sum; rw [h] at this; simp at this
  · rfl

lemma fiber_card (b m p : ℕ) (hp : p ≤ m) (hpb : p < b) :
    (univ.filter (fun c : Composition (m+1) =>
      (c.blocks.all fun part => decide (part ≤ b)) = true ∧ c.blocks.headI = p+1)).card
      = fb b (m-p) := by
  unfold fb
  refine Finset.card_bij' (fun c hc => ⟨c.blocks.tail, ?_, ?_⟩)
    (fun c _ => ⟨(p+1) :: c.blocks, ?_, ?_⟩) ?_ ?_ ?_ ?_
  · intro i hi
    exact c.blocks_pos (by rw [comp_cons c]; exact List.mem_cons_of_mem _ hi)
  · have h1 := c.blocks_sum
    rw [comp_cons c, List.sum_cons] at h1
    simp only [mem_filter, mem_univ, true_and] at hc
    omega
  · intro i hi
    rcases List.mem_cons.mp hi with h | h
    · omega
    · exact c.blocks_pos h
  · simp only [List.sum_cons, Composition.blocks_sum]; omega
  · intro c hc
    simp only [mem_filter, mem_univ, true_and, List.all_eq_true, decide_eq_true_eq] at hc ⊢
    intro x hx
    exact hc.1 x (by rw [comp_cons c]; exact List.mem_cons_of_mem _ hx)
  · intro c hc
    simp only [mem_filter, mem_univ, true_and, List.all_eq_true, decide_eq_true_eq,
      List.mem_cons, forall_eq_or_imp, List.headI_cons] at hc ⊢
    exact ⟨⟨by omega, hc⟩, trivial⟩
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    apply Composition.ext
    simp only
    rw [← hc.2]; exact (comp_cons c).symm
  · intro c hc
    apply Composition.ext
    simp

lemma fb_rec (b m : ℕ) : fb b (m+1) = ∑ p ∈ range (m+1), if p < b then fb b (m-p) else 0 := by
  have key := Finset.card_eq_sum_card_fiberwise (s := univ.filter (fun c : Composition (m+1) =>
      (c.blocks.all fun part => decide (part ≤ b)) = true)) (t := range (m+1))
      (f := fun c => c.blocks.headI - 1) (by
        intro c _
        have h1 := c.blocks_sum
        rw [comp_cons c, List.sum_cons] at h1
        have h2 := c.blocks_pos (show c.blocks.headI ∈ c.blocks by rw [comp_cons c]; exact List.mem_cons_self)
        simp only [coe_range, Set.mem_Iio]; omega)
  unfold fb at key ⊢
  rw [key]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [mem_range] at hp
  rw [Finset.filter_filter]
  have hpos : ∀ c : Composition (m+1), 1 ≤ c.blocks.headI := fun c =>
    c.blocks_pos (by rw [comp_cons c]; exact List.mem_cons_self)
  split_ifs with hpb
  · rw [← fb, ← fiber_card b m p (by omega) hpb]
    congr 1
    apply Finset.filter_congr
    intro c _
    have := hpos c
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro c - ⟨h1, h2⟩
    simp only [List.all_eq_true, decide_eq_true_eq] at h1
    have := h1 _ (by rw [comp_cons c]; exact List.mem_cons_self)
    have := hpos c
    omega


lemma sum_ite_lt (g : ℕ → ℕ) (b N : ℕ) (h : b ≤ N) :
    (∑ p ∈ range N, if p < b then g p else 0) = ∑ p ∈ range b, g p := by
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have h1 : (∑ p ∈ Ico b N, if p < b then g p else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_Ico] at hp
    rw [if_neg (by omega)]
  rw [h1, add_zero]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_range] at hp
  rw [if_pos hp]

lemma fb_rec' (b m : ℕ) (h : b ≤ m + 1) : fb b (m+1) = ∑ p ∈ range b, fb b (m-p) := by
  rw [fb_rec, sum_ite_lt _ _ _ h]

lemma fb_step (b m : ℕ) (hb : 1 ≤ b) (h : b ≤ m) :
    fb b (m+2) + fb b (m+1-b) = 2 * fb b (m+1) := by
  have A := fb_rec' b (m+1) (by omega)
  have B := fb_rec' b m (by omega)
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b-1, by omega⟩
  rw [Finset.sum_range_succ'] at A
  rw [Finset.sum_range_succ] at B
  have e1 : ∀ p ∈ range c, fb (c+1) (m + 1 - (p+1)) = fb (c+1) (m - p) := by
    intro p _; congr 1; omega
  rw [Finset.sum_congr rfl e1, Nat.sub_zero] at A
  have e2 : m + 1 - (c+1) = m - c := by omega
  rw [e2, show m + 2 = m + 1 + 1 from rfl]
  omega

lemma geom2 (b : ℕ) : (∑ j ∈ range b, 2 ^ j) + 1 = 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma fb_n (b : ℕ) (hb : 1 ≤ b) : fb b (b+1) + 1 = 2 ^ b := by
  rw [fb_rec' b b (by omega)]
  have e : ∀ p ∈ range b, fb b (b - p) = 2 ^ (b - 1 - p) := by
    intro p hp
    rw [Finset.mem_range] at hp
    rw [fb_full b (b-p) (by omega)]
    congr 1; omega
  rw [Finset.sum_congr rfl e, Finset.sum_range_reflect (fun j => 2 ^ j) b, geom2]

lemma fb_div (b s : ℕ) (hs : 1 ≤ s) (hsb : s ≤ b) : 2 ^ (s - 1) ∣ fb b (b + 1 + s) := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp
    have ih' := ih hs0 (by omega)
    have hstep := fb_step b (b + s) (by omega) (by omega)
    have e1 : b + s + 2 = b + 1 + (s + 1) := by omega
    have e2 : b + s + 1 - b = s + 1 := by omega
    have e3 : b + s + 1 = b + 1 + s := by omega
    rw [e1, e2, e3, fb_full b (s+1) (by omega)] at hstep
    have hd : 2 ^ (s + 1 - 1) ∣ 2 * fb b (b + 1 + s) := by
      obtain ⟨t, ht⟩ := ih'
      refine ⟨t, ?_⟩
      rw [ht]
      obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s-1, by omega⟩
      simp [pow_succ]; ring
    rw [← hstep] at hd
    have h2 : 2 ^ (s + 1 - 1) ∣ 2 ^ (s + 1 - 1) := dvd_rfl
    rw [show s + 1 - 1 = s by omega] at hd h2 ⊢
    exact (Nat.dvd_add_left h2).mp hd


lemma dig0 (q x y : ℕ) (hq : 0 < q) (hx : x < q^2) (hy : y < q^2) :
    (x * q^2 + y) / q^3 % q = x / q := by
  have h1 : (x * q^2 + y) / q^2 = x := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hy, zero_add]
  rw [show q^3 = q^2 * q by ring, ← Nat.div_div_eq_div_mul, h1]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul hq]; nlinarith

lemma dig1 (q x y : ℕ) (hq : 0 < q) (hy : y < q^2) :
    (x * q^2 + y) / q^2 % q = x % q := by
  have h1 : (x * q^2 + y) / q^2 = x := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hy, zero_add]
  rw [h1]

lemma dig2 (q x y : ℕ) (hq : 0 < q) (hy : y < q^2) :
    (x * q^2 + y) / q^1 % q = y / q := by
  rw [pow_one, show x * q^2 + y = y + (x * q) * q by ring, Nat.add_mul_div_right _ _ hq,
    Nat.add_mul_mod_self_right]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul hq]; nlinarith

lemma dig3 (q x y : ℕ) :
    (x * q^2 + y) / q^0 % q = y % q := by
  rw [pow_zero, Nat.div_one, show x * q^2 + y = y + (x * q) * q by ring, Nat.add_mul_mod_self_right]

def w (n : ℕ) (A : ℤ) : ℕ := OMA.S_oeis_a233332.angleWays n A

lemma term_eq (n k m : ℕ) :
    (∏ i : Fin 4, OMA.S_oeis_a233332.angleWays n (OMA.S_oeis_a233332.availableAngle n k m i)) =
      w n (k + (OMA.S_oeis_a233332.coreParameter n m 3 : ℤ) - OMA.S_oeis_a233332.coreParameter n m 0) *
      w n ((n:ℤ) - k + (OMA.S_oeis_a233332.coreParameter n m 0 : ℤ) - OMA.S_oeis_a233332.coreParameter n m 1) *
      w n (k + (OMA.S_oeis_a233332.coreParameter n m 1 : ℤ) - OMA.S_oeis_a233332.coreParameter n m 2) *
      w n ((n:ℤ) - k + (OMA.S_oeis_a233332.coreParameter n m 2 : ℤ) - OMA.S_oeis_a233332.coreParameter n m 3) := by
  rw [Fin.prod_univ_four]
  simp only [OMA.S_oeis_a233332.availableAngle, w]
  have e0 : ((0 : Fin 4) - 1) = 3 := by decide
  have e1 : ((1 : Fin 4) - 1) = 0 := by decide
  have e2 : ((2 : Fin 4) - 1) = 1 := by decide
  have e3 : ((3 : Fin 4) - 1) = 2 := by decide
  rw [e0, e1, e2, e3]
  simp [Nat.even_iff]

lemma core_eq (n x y : ℕ) (hn : 2 ≤ n) (hx : x < (n-1)^2) (hy : y < (n-1)^2) :
    OMA.S_oeis_a233332.coreParameter n (x * (n-1)^2 + y) 0 = 1 + x / (n-1) ∧
    OMA.S_oeis_a233332.coreParameter n (x * (n-1)^2 + y) 1 = 1 + x % (n-1) ∧
    OMA.S_oeis_a233332.coreParameter n (x * (n-1)^2 + y) 2 = 1 + y / (n-1) ∧
    OMA.S_oeis_a233332.coreParameter n (x * (n-1)^2 + y) 3 = 1 + y % (n-1) := by
  simp only [OMA.S_oeis_a233332.coreParameter]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.val_zero]; rw [dig0 _ _ _ (by omega) hx hy]
  · simp only [Fin.val_one]; rw [dig1 _ _ _ (by omega) hy]
  · simp only [Fin.val_two]; rw [dig2 _ _ _ (by omega) hy]
  · show 1 + (x * (n - 1) ^ 2 + y) / (n - 1) ^ (3 - 3) % (n - 1) = _
    rw [dig3]


lemma sum_range_mul' (f : ℕ → ℕ) (a b : ℕ) :
    ∑ m ∈ range (a * b), f m = ∑ x ∈ range a, ∑ y ∈ range b, f (x * b + y) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show (a+1) * b = a * b + b by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma sym_sum (G : ℕ → ℕ → ℕ) (Q : ℕ) (hG : ∀ x y, x < Q → y < Q → G x y = G y x) :
    ∑ x ∈ range Q, ∑ y ∈ range Q, G x y =
      ∑ x ∈ range Q, G x x + 2 * ∑ x ∈ range Q, ∑ y ∈ range x, G x y := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    have h1 : ∑ x ∈ range Q, G x Q = ∑ y ∈ range Q, G Q y :=
      Finset.sum_congr rfl (fun x hx => hG x Q (by simp at hx; omega) (by omega))
    rw [h1, ih (fun x y hx hy => hG x y (by omega) (by omega))]
    ring

lemma w_neg (n : ℕ) (A : ℤ) (h : A < 0) : w n A = 0 := by
  simp [w, OMA.S_oeis_a233332.angleWays, h]

lemma w_fb (n : ℕ) (A : ℤ) (h : 0 ≤ A) : w n A = fb (n-1) A.toNat := by
  simp [w, OMA.S_oeis_a233332.angleWays, not_lt.mpr h, fb]

lemma w_small (n : ℕ) (A : ℤ) (h1 : 1 ≤ A) (h2 : A ≤ (n:ℤ) - 1) : w n A = 2 ^ (A.toNat - 1) := by
  rw [w_fb n A (by omega), fb_full _ _ (by omega)]

lemma w_zero (n : ℕ) : w n 0 = 1 := by
  rw [w_fb n 0 le_rfl]; exact fb_zero _

lemma w_n (n : ℕ) (hn : 2 ≤ n) : w n n + 1 = 2 ^ (n-1) := by
  rw [w_fb n n (by omega)]
  have := fb_n (n-1) (by omega)
  rw [show n - 1 + 1 = n by omega] at this
  simpa using this

def ex (n : ℕ) (A : ℤ) : ℕ :=
  if A ≤ 0 then 0 else if A < n then (A-1).toNat else if A = n then 0 else (A - n - 1).toNat

lemma w_dvd (n : ℕ) (hn : 2 ≤ n) (A : ℤ) (hA : A ≤ 2 * (n:ℤ) - 1) : 2 ^ ex n A ∣ w n A := by
  unfold ex
  split_ifs with h1 h2 h3
  · simp
  · rw [w_small n A (by omega) (by omega)]
    exact pow_dvd_pow 2 (by omega)
  · simp
  · rw [w_fb n A (by omega)]
    have := fb_div (n-1) (A.toNat - n) (by omega) (by omega)
    rw [show n - 1 + 1 + (A.toNat - n) = A.toNat by omega] at this
    exact (pow_dvd_pow 2 (by omega)).trans this

lemma ex_lb (n : ℕ) (A : ℤ) (h : 0 ≤ A) :
    (A ≤ (n:ℤ) - 1 ∧ A ≤ (ex n A : ℤ) + 1) ∨ ((n:ℤ) ≤ A ∧ A ≤ (ex n A : ℤ) + n + 1) := by
  unfold ex
  split_ifs <;> omega

lemma arith (n k : ℕ) (a0 a1 a2 a3 : ℤ) (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n)
    (h0 : 1 ≤ a0 ∧ a0 ≤ (n:ℤ) - 1) (h1 : 1 ≤ a1 ∧ a1 ≤ (n:ℤ) - 1)
    (h2 : 1 ≤ a2 ∧ a2 ≤ (n:ℤ) - 1) (h3 : 1 ≤ a3 ∧ a3 ≤ (n:ℤ) - 1)
    (hne : ¬ (a0 = a2 ∧ a1 = a3))
    (p0 : 0 ≤ (k:ℤ) + a3 - a0) (p1 : 0 ≤ (n:ℤ) - k + a0 - a1)
    (p2 : 0 ≤ (k:ℤ) + a1 - a2) (p3 : 0 ≤ (n:ℤ) - k + a2 - a3) :
    n - 4 ≤ ex n ((k:ℤ) + a3 - a0) + ex n ((n:ℤ) - k + a0 - a1) + ex n ((k:ℤ) + a1 - a2) +
      ex n ((n:ℤ) - k + a2 - a3) := by
  have q0 := ex_lb n _ p0
  have q1 := ex_lb n _ p1
  have q2 := ex_lb n _ p2
  have q3 := ex_lb n _ p3
  generalize ex n ((k:ℤ) + a3 - a0) = e0 at *
  generalize ex n ((n:ℤ) - k + a0 - a1) = e1 at *
  generalize ex n ((k:ℤ) + a1 - a2) = e2 at *
  generalize ex n ((n:ℤ) - k + a2 - a3) = e3 at *
  omega


lemma prod_dvd (n k : ℕ) (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) (a0 a1 a2 a3 : ℕ)
    (h0 : 1 ≤ a0 ∧ a0 ≤ n - 1) (h1 : 1 ≤ a1 ∧ a1 ≤ n - 1)
    (h2 : 1 ≤ a2 ∧ a2 ≤ n - 1) (h3 : 1 ≤ a3 ∧ a3 ≤ n - 1)
    (hne : ¬ (a0 = a2 ∧ a1 = a3)) :
    2 ^ (n-4) ∣ w n ((k:ℤ) + (a3:ℤ) - a0) * w n ((n:ℤ) - k + (a0:ℤ) - a1) *
      w n ((k:ℤ) + (a1:ℤ) - a2) * w n ((n:ℤ) - k + (a2:ℤ) - a3) := by
  by_cases p0 : (k:ℤ) + (a3:ℤ) - a0 < 0
  · rw [w_neg n _ p0]; simp
  by_cases p1 : (n:ℤ) - k + (a0:ℤ) - a1 < 0
  · rw [w_neg n _ p1]; simp
  by_cases p2 : (k:ℤ) + (a1:ℤ) - a2 < 0
  · rw [w_neg n _ p2]; simp
  by_cases p3 : (n:ℤ) - k + (a2:ℤ) - a3 < 0
  · rw [w_neg n _ p3]; simp
  simp only [not_lt] at p0 p1 p2 p3
  have ha := arith n k a0 a1 a2 a3 hn hk1 hk2 (by omega) (by omega) (by omega) (by omega)
    (by omega) p0 p1 p2 p3
  refine (pow_dvd_pow 2 ha).trans ?_
  rw [pow_add, pow_add, pow_add]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (w_dvd n (by omega) _ (by omega))
    (w_dvd n (by omega) _ (by omega))) (w_dvd n (by omega) _ (by omega)))
    (w_dvd n (by omega) _ (by omega))

lemma pow_zmod_zero (n a : ℕ) (h : n - 3 ≤ a) : ((2 ^ a : ℕ) : ZMod (2 ^ (n-3))) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 h)

lemma diag_mod (n k : ℕ) (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) (a0 a1 : ℕ) :
    ((w n ((k:ℤ) + (a1:ℤ) - a0) * w n ((n:ℤ) - k + (a0:ℤ) - a1) *
      w n ((k:ℤ) + (a1:ℤ) - a0) * w n ((n:ℤ) - k + (a0:ℤ) - a1) : ℕ) : ZMod (2 ^ (n-3))) =
      (((if a0 = a1 + k then 1 else 0) + (if a1 = a0 + (n - k) then 1 else 0) : ℕ) :
        ZMod (2 ^ (n-3))) := by
  have hwn : (w n (n:ℤ) : ZMod (2 ^ (n-3))) = -1 := by
    have h := w_n n (by omega)
    have h2 : ((w n n + 1 : ℕ) : ZMod (2 ^ (n-3))) = 0 := by
      rw [h]; exact pow_zmod_zero n _ (by omega)
    push_cast at h2
    exact eq_neg_of_add_eq_zero_left h2
  by_cases p0 : (k:ℤ) + (a1:ℤ) - a0 < 0
  · rw [w_neg n _ p0, if_neg (by omega), if_neg (by omega)]; simp
  by_cases p1 : (n:ℤ) - k + (a0:ℤ) - a1 < 0
  · rw [w_neg n _ p1, if_neg (by omega), if_neg (by omega)]; simp
  simp only [not_lt] at p0 p1
  by_cases z0 : (k:ℤ) + (a1:ℤ) - a0 = 0
  · rw [z0, show (n:ℤ) - k + (a0:ℤ) - a1 = n by omega, if_pos (by omega), if_neg (by omega),
      w_zero]
    push_cast
    rw [hwn]; ring
  by_cases z1 : (n:ℤ) - k + (a0:ℤ) - a1 = 0
  · rw [z1, show (k:ℤ) + (a1:ℤ) - a0 = n by omega, if_neg (by omega), if_pos (by omega),
      w_zero]
    push_cast
    rw [hwn]; ring
  rw [if_neg (by omega), if_neg (by omega), w_small n _ (by omega) (by omega),
    w_small n ((n:ℤ) - k + (a0:ℤ) - a1) (by omega) (by omega), ← pow_add, ← pow_add, ← pow_add,
    pow_zmod_zero n _ (by omega)]
  simp

lemma ind_sum (n k : ℕ) (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    ∑ u ∈ range (n-1), ∑ v ∈ range (n-1),
      ((if u = v + k then 1 else 0) + (if v = u + (n - k) then 1 else 0)) = n - 2 := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if u = v + k then 1 else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  have e1 : ∀ v ∈ range (n-1), (if v + k < n - 1 then 1 else 0) =
      (if v < n - 1 - k then (fun _ => 1) v else 0) := by
    intro v _; by_cases h : v < n - 1 - k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have e2 : ∀ u ∈ range (n-1), (if u + (n - k) < n - 1 then 1 else 0) =
      (if u < k - 1 then (fun _ => 1) u else 0) := by
    intro v _; by_cases h : v < k - 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, sum_ite_lt _ _ _ (by omega),
    sum_ite_lt _ _ _ (by omega)]
  simp
  omega


lemma Texp (n k x y : ℕ) (hn : 4 ≤ n) (hx : x < (n-1)^2) (hy : y < (n-1)^2) :
    (∏ i : Fin 4, OMA.S_oeis_a233332.angleWays n
      (OMA.S_oeis_a233332.availableAngle n k (x * (n-1)^2 + y) i)) =
    w n ((k:ℤ) + ((1 + y % (n-1) : ℕ) : ℤ) - ((1 + x / (n-1) : ℕ) : ℤ)) *
      w n ((n:ℤ) - k + ((1 + x / (n-1) : ℕ) : ℤ) - ((1 + x % (n-1) : ℕ) : ℤ)) *
      w n ((k:ℤ) + ((1 + x % (n-1) : ℕ) : ℤ) - ((1 + y / (n-1) : ℕ) : ℤ)) *
      w n ((n:ℤ) - k + ((1 + y / (n-1) : ℕ) : ℤ) - ((1 + y % (n-1) : ℕ) : ℤ)) := by
  obtain ⟨c0, c1, c2, c3⟩ := core_eq n x y (by omega) hx hy
  rw [term_eq, c0, c1, c2, c3]

lemma div_lt_q (q x : ℕ) (hq : 0 < q) (hx : x < q^2) : x / q < q := by
  rw [Nat.div_lt_iff_lt_mul hq]; nlinarith

theorem final (n k : ℕ) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    Nat.ModEq (2 ^ (n - 3)) (OMA.S_oeis_a233332.coronaCount n k) (n - 2) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn4
  · exact Nat.mod_one _
  have hn4 : 4 ≤ n := hn4
  have hk2' : 2 * k ≤ n := by omega
  have hqpos : 0 < n - 1 := by omega
  let T : ℕ → ℕ := fun m => ∏ i : Fin 4, OMA.S_oeis_a233332.angleWays n
      (OMA.S_oeis_a233332.availableAngle n k m i)
  have hc : OMA.S_oeis_a233332.coronaCount n k =
      ∑ x ∈ range ((n-1)^2), ∑ y ∈ range ((n-1)^2), T (x * (n-1)^2 + y) := by
    unfold OMA.S_oeis_a233332.coronaCount
    rw [show (n-1)^4 = (n-1)^2 * (n-1)^2 by ring, sum_range_mul']
  have hsym : ∀ x y, x < (n-1)^2 → y < (n-1)^2 → T (x * (n-1)^2 + y) = T (y * (n-1)^2 + x) := by
    intro x y hx hy
    simp only [T]
    rw [Texp n k x y hn4 hx hy, Texp n k y x hn4 hy hx]
    ring
  rw [hc, sym_sum (fun x y => T (x * (n-1)^2 + y)) _ hsym]
  have hoff : 2 ^ (n - 3) ∣ 2 * ∑ x ∈ range ((n-1)^2), ∑ y ∈ range x, T (x * (n-1)^2 + y) := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ, mul_comm]
    apply mul_dvd_mul_left
    apply Finset.dvd_sum
    intro x hx
    apply Finset.dvd_sum
    intro y hy
    simp only [Finset.mem_range] at hx hy
    simp only [T]
    rw [Texp n k x y hn4 hx (by omega)]
    have h1 := div_lt_q _ x hqpos hx
    have h2 := div_lt_q _ y hqpos (by omega)
    have h3 := Nat.mod_lt x hqpos
    have h4 := Nat.mod_lt y hqpos
    have ex := Nat.div_add_mod x (n-1)
    have ey := Nat.div_add_mod y (n-1)
    generalize x / (n-1) = A at *
    generalize y / (n-1) = B at *
    generalize x % (n-1) = C at *
    generalize y % (n-1) = D at *
    apply prod_dvd n k hn4 hk1 hk2' _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    intro ⟨e1, e2⟩
    have : A = B := by omega
    have : C = D := by omega
    subst A C
    omega
  have hdiag : ∑ x ∈ range ((n-1)^2), T (x * (n-1)^2 + x) =
      ∑ u ∈ range (n-1), ∑ v ∈ range (n-1), T ((u * (n-1) + v) * (n-1)^2 + (u * (n-1) + v)) := by
    rw [show (n-1)^2 = (n-1) * (n-1) by ring, sum_range_mul']
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hoff, add_zero, hdiag,
    ← ind_sum n k hn4 hk1 hk2']
  have hterm : ∀ u ∈ range (n-1), ∀ v ∈ range (n-1),
      ((T ((u * (n-1) + v) * (n-1)^2 + (u * (n-1) + v)) : ℕ) : ZMod (2 ^ (n-3))) =
      (((if 1 + u = (1 + v) + k then 1 else 0) + (if 1 + v = (1 + u) + (n - k) then 1 else 0) : ℕ) :
        ZMod (2 ^ (n-3))) := by
    intro u hu v hv
    simp only [Finset.mem_range] at hu hv
    have hx : u * (n-1) + v < (n-1)^2 := by nlinarith
    have e1 : (u * (n-1) + v) / (n-1) = u := by
      rw [add_comm, Nat.add_mul_div_right _ _ hqpos, Nat.div_eq_of_lt hv, zero_add]
    have e2 : (u * (n-1) + v) % (n-1) = v := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    simp only [T]
    rw [Texp n k _ _ hn4 hx hx, e1, e2]
    exact diag_mod n k hn4 hk1 hk2' (1 + u) (1 + v)
  simp only [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [hterm u hu v hv]
  have c1 : (1 + u = 1 + v + k) ↔ (u = v + k) := by omega
  have c2 : (1 + v = 1 + u + (n - k)) ↔ (v = u + (n - k)) := by omega
  simp only [c1, c2]

end A233Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a233332.main := A233Aux.final
