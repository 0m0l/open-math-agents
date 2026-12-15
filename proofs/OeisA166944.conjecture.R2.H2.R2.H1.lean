import OMAReductions.R_OeisA166944_conjecture_R2_H2_R2
import Mathlib

namespace A166944H1

open OeisA166944

def memL : List Nat → Nat → Bool
  | [], _ => false
  | x :: l, n => Nat.beq x n || memL l n

theorem memL_iff (l : List Nat) (n : Nat) : memL l n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [memL]
  | cons x l ih =>
    rw [memL, Bool.or_eq_true, Nat.beq_eq, ih, List.mem_cons]
    exact ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr,
      fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩

def step (n p : Nat) : Nat :=
  if n % 2 = 0 then p + Nat.gcd n p else p + Nat.gcd (n - 2) p

theorem a_step (n : Nat) : a (n + 2) = step (n + 2) (a (n + 1)) := by
  first
  | rfl
  | (simp only [a, step])

def EL : List Nat := [5, 9, 15, 17, 45, 47, 51, 79, 141, 315, 317, 343, 663, 1323, 1339, 2661, 2667, 2675, 2705, 2711]

def cnd (n p q : Nat) : Bool :=
  (!(Nat.ble 663 n && Nat.ble n 2661 && !memL [663, 1323, 2661] n) || !(Nat.beq (q - p) (n - 2))) &&
  (!(Nat.beq (n % 2) 1 && Nat.blt 1 (q - p)) || memL EL n)

def H (k0 p : Nat) (m : Nat) : Nat × Bool :=
  Nat.rec (motive := fun _ => Nat × Bool) (p, true)
    (fun j ih => (step (k0 + j + 2) ih.1,
      ih.2 && cnd (k0 + j + 2) ih.1 (step (k0 + j + 2) ih.1))) m

theorem H_succ (k0 p m : Nat) : H k0 p (m + 1) =
    (step (k0 + m + 2) (H k0 p m).1,
      (H k0 p m).2 && cnd (k0 + m + 2) (H k0 p m).1 (step (k0 + m + 2) (H k0 p m).1)) := rfl

theorem H_spec (k0 : Nat) : ∀ m, (H k0 (a (k0 + 1)) m).1 = a (k0 + m + 1) ∧
    ((H k0 (a (k0 + 1)) m).2 = true →
      ∀ n, k0 + 2 ≤ n → n ≤ k0 + m + 1 → cnd n (a (n - 1)) (a n) = true) := by
  intro m
  induction m with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro _ n h1 h2
    omega
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [H_succ]
    have e : k0 + (m + 1) + 1 = k0 + m + 2 := by omega
    refine ⟨by rw [ih1, e, ← a_step], ?_⟩
    intro h n hn1 hn2
    rw [Bool.and_eq_true] at h
    by_cases hnk : n ≤ k0 + m + 1
    · exact ih2 h.1 n hn1 hnk
    · have hn : n = k0 + m + 2 := by omega
      subst hn
      have h2 := h.2
      rw [ih1, ← a_step] at h2
      exact h2

def chk1 (x y : Nat × Nat) : Bool :=
  Nat.blt x.1 y.1 && Nat.beq (H x.1 x.2 (y.1 - x.1)).1 y.2 && (H x.1 x.2 (y.1 - x.1)).2

def chainOK (E : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | [x] => Nat.beq x.1 E
  | x :: y :: t => chk1 x y && chainOK E (y :: t)

theorem chain_spec (E : Nat) : ∀ (l : List (Nat × Nat)) (x : Nat × Nat), chainOK E (x :: l) = true →
    x.2 = a (x.1 + 1) → ∀ n, x.1 + 2 ≤ n → n ≤ E + 1 → cnd n (a (n - 1)) (a n) = true := by
  intro l
  induction l with
  | nil =>
    intro x h _ n h1 h2
    rw [chainOK, Nat.beq_eq] at h
    omega
  | cons y t ih =>
    intro x h hx n h1 h2
    rw [chainOK, Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    rw [chk1, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
    obtain ⟨⟨hlt, hv⟩, hok⟩ := hc
    rw [hx] at hv hok
    have hs := H_spec x.1 (y.1 - x.1)
    have e : x.1 + (y.1 - x.1) + 1 = y.1 + 1 := by omega
    rw [e] at hs
    by_cases hny : n ≤ y.1 + 1
    · exact hs.2 hok n h1 hny
    · have hy : y.2 = a (y.1 + 1) := by rw [← hv, hs.1]
      exact ih y hrest hy n (by omega) h2

def CP : List (Nat × Nat) := [(0,2),(250,563),(500,1161),(750,2071),(1000,2321),(1250,2571),(1500,4159),(1750,4409),(2000,4659),(2250,4909),(2500,5159),(2750,8169),(3000,8419),(3250,8669),(3500,8919),(3750,9169),(4000,9419),(4250,9669),(4500,9919),(4750,10169),(5000,10419),(5250,10669),(5317,10736)]

theorem CP_ok : chainOK 5317 CP = true := by decide +kernel

theorem W (n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 5318) : cnd n (a (n - 1)) (a n) = true :=
  chain_spec 5317 _ (0, 2) CP_ok rfl n h1 h2

theorem d_eq (n : Nat) : d n = a n - a (n - 1) := rfl

theorem W1 (r : Nat) (h1 : 661 ≤ r) (h2 : r ≤ 2659) (hd : d (r + 2) = r) :
    r = 661 ∨ r = 1321 ∨ r = 2659 := by
  have hw := W (r + 2) (by omega) (by omega)
  unfold cnd at hw
  rw [Bool.and_eq_true] at hw
  have hc := hw.1
  rw [← d_eq] at hc
  have e : Nat.beq (d (r + 2)) (r + 2 - 2) = true := by rw [Nat.beq_eq, hd]; omega
  rw [e] at hc
  have e1 : Nat.ble 663 (r + 2) = true := by rw [Nat.ble_eq]; omega
  have e2 : Nat.ble (r + 2) 2661 = true := by rw [Nat.ble_eq]; omega
  rw [e1, e2] at hc
  cases hm : memL [663, 1323, 2661] (r + 2) with
  | false => rw [hm] at hc; exact absurd hc (by decide)
  | true =>
    rw [memL_iff] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega

theorem W2 (n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 5318) (hodd : n % 2 ≠ 0) (hd : 1 < d n) : n ∈ EL := by
  have hw := W n h1 h2
  unfold cnd at hw
  rw [Bool.and_eq_true] at hw
  have hc := hw.2
  rw [← d_eq] at hc
  have e1 : Nat.beq (n % 2) 1 = true := by rw [Nat.beq_eq]; omega
  have e2 : Nat.blt 1 (d n) = true := by rw [Nat.blt_eq]; exact hd
  rw [e1, e2] at hc
  rw [← memL_iff]
  simpa using hc

theorem sqrt_bounds (m s : Nat) (h1 : m < (s + 1) * (s + 1)) (h2 : s * s ≤ m) : m.sqrt = s := by
  have a1 := Nat.sqrt_le m
  have a2 : m < (m.sqrt + 1) * (m.sqrt + 1) := Nat.lt_succ_sqrt m
  rcases Nat.lt_trichotomy m.sqrt s with h | h | h
  · have : m.sqrt + 1 ≤ s := h
    have := Nat.mul_le_mul this this
    omega
  · exact h
  · have : s + 1 ≤ m.sqrt := h
    have := Nat.mul_le_mul this this
    omega

end A166944H1

namespace A166944H1

open OeisA166944

theorem card_bound (r : ℕ) (F : Finset ℕ) (hF : ∀ n ∈ EL, r + 2 < n → n ≤ 2 * r → n ∈ F)
    (hr : 2 * r ≤ 5318) :
    (((Finset.Ioc (r + 2) (2 * r)).filter (fun n ↦ 1 < d n)).filter (fun n ↦ n % 2 ≠ 0)).card
      ≤ F.card := by
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
  obtain ⟨⟨⟨hlo, hhi⟩, hd1⟩, hodd⟩ := hn
  exact hF n (W2 n (by omega) (by omega) hodd hd1) hlo hhi

end A166944H1

theorem OMA.solution : OMA.R_OeisA166944_conjecture_R2_H2_R2.H1 := by
  intro r h1 h2 hd
  show (((Finset.Ioc (r + 2) (2 * r)).filter (fun n ↦ 1 < OeisA166944.d n)).filter
      (fun n ↦ n % 2 ≠ 0)).card ≤ (r - 2) / (2 * (4 * r + 1).sqrt) -
      2 * ((r - 2) / (2 * (4 * r + 1).sqrt)) / 3
  rcases A166944H1.W1 r h1 h2 hd with rfl | rfl | rfl
  · have hs : (4 * 661 + 1).sqrt = 51 := A166944H1.sqrt_bounds _ _ (by norm_num) (by norm_num)
    rw [hs]
    have hc := A166944H1.card_bound 661 ∅ (by decide) (by norm_num)
    rw [Finset.card_empty] at hc
    omega
  · have hs : (4 * 1321 + 1).sqrt = 72 := A166944H1.sqrt_bounds _ _ (by norm_num) (by norm_num)
    rw [hs]
    have hc := A166944H1.card_bound 1321 {1339} (by decide) (by norm_num)
    have h1c : ({1339} : Finset ℕ).card = 1 := by decide
    rw [h1c] at hc
    omega
  · have hs : (4 * 2659 + 1).sqrt = 103 := A166944H1.sqrt_bounds _ _ (by norm_num) (by norm_num)
    rw [hs]
    have hc := A166944H1.card_bound 2659 {2667, 2675, 2705, 2711} (by decide) (by norm_num)
    have h4c : ({2667, 2675, 2705, 2711} : Finset ℕ).card = 4 := by decide
    rw [h4c] at hc
    omega
