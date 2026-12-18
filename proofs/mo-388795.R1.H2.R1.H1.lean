import OMAReductions.R_mo_388795_R1_H2_R1

namespace P21M

open OMA.S_mo_388795 Finset

def fv (n : ℕ) : ℕ := (n ^ 2 - n + 4) / 2

def gB (n : ℕ) : Bool := Nat.gcd (fv n % 510) 510 == 1

def W (x L : ℕ) : ℕ := ((Icc x (x + L - 1)).filter (fun n => gB n = true)).card

def WL (x L : ℕ) : ℕ := ((List.range' x L).filter gB).length
def g1 (n : ℕ) : ℕ := if gB n then 1 else 0
def loop (M c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, r, cur => cur ≤ c && loop M c k (r + 1) (cur + g1 (r + M) - g1 r)

theorem W_eq (x L : ℕ) (hL : 1 ≤ L) : W x L = WL x L := by
  unfold W WL
  show Multiset.card (Multiset.filter (fun n => gB n = true)
    ((List.range' x (x + L - 1 + 1 - x) : List ℕ) : Multiset ℕ)) = _
  rw [Multiset.filter_coe, Multiset.coe_card, show x + L - 1 + 1 - x = L by omega]
  simp

theorem WL_succ (r M : ℕ) : WL r (M + 1) = g1 r + WL (r + 1) M := by
  unfold WL g1
  rw [List.range'_succ, List.filter_cons]
  by_cases h : gB r = true
  · simp [h]; omega
  · simp [h]

theorem WL_snoc (r M : ℕ) : WL r (M + 1) = WL r M + g1 (r + M) := by
  unfold WL g1
  rw [List.range'_concat, List.filter_append, List.length_append]
  by_cases h : gB (r + M) = true
  · simp [List.filter, h]
  · simp [List.filter, h]

theorem WL_next (r M : ℕ) : WL (r + 1) M = WL r M + g1 (r + M) - g1 r := by
  have h1 := WL_succ r M
  have h2 := WL_snoc r M
  omega

theorem loop_ok (M c : ℕ) : ∀ k r cur, cur = WL r M → loop M c k r cur = true →
    ∀ i < k, WL (r + i) M ≤ c := by
  intro k
  induction k with
  | zero => intro r cur _ _ i hi; omega
  | succ k ih =>
    intro r cur hcur hl i hi
    simp only [loop, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases i with _ | i
    · simpa [← hcur] using hl.1
    · have := ih (r + 1) _ (by rw [hcur, WL_next]) hl.2 i (by omega)
      rwa [show r + 1 + i = r + (i + 1) by ring] at this


theorem chk_of (M c : ℕ) (hM : 1 ≤ M) (h : loop M c 1020 0 (WL 0 M) = true) :
    ∀ r < 1020, W r M ≤ c := by
  intro r hr
  rw [W_eq r M hM]
  simpa using loop_ok M c 1020 0 _ rfl h r hr

theorem fv_shift (x : ℕ) : fv (x + 1020) = fv x + 510 * (2 * x + 1019) := by
  unfold fv
  have h1 : x ≤ x ^ 2 := by nlinarith
  have h2 : (x + 1020) ^ 2 = x ^ 2 + 2040 * x + 1040400 := by ring
  have h3 : (x ^ 2 - x) % 2 = 0 := by
    have e : x ^ 2 - x = x * (x - 1) := by
      rw [sq, Nat.mul_sub_one]
    rw [e]
    exact Nat.even_iff.mp (Nat.even_mul_pred_self x)
  rw [h2]
  generalize x ^ 2 = y at *
  omega

theorem gB_shift (x : ℕ) : gB (x + 1020) = gB x := by
  unfold gB
  rw [fv_shift, Nat.add_mul_mod_self_left]

theorem gB_period (x k : ℕ) : gB (x + 1020 * k) = gB x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x + 1020 * (k + 1) = (x + 1020 * k) + 1020 by ring, gB_shift, ih]

theorem prime_gB (n : ℕ) (hn : 50 ≤ n) (hp : (fv n).Prime) : gB n = true := by
  have big : 1227 ≤ fv n := by
    unfold fv
    have : 50 * n ≤ n ^ 2 := by nlinarith
    omega
  have hc : Nat.Coprime (fv n) 510 := by
    rcases Nat.coprime_or_dvd_of_prime hp 510 with h | h
    · exact h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
  unfold gB
  rw [← Nat.gcd_rec 510 (fv n), Nat.gcd_comm]
  simpa using hc

theorem C_le_W (a L : ℕ) (ha : 50 ≤ a) : C a (a + L - 1) ≤ W a L := by
  unfold C W
  apply card_le_card
  intro n hn
  simp only [mem_filter, mem_Icc] at hn ⊢
  exact ⟨hn.1, prime_gB n (by omega) hn.2⟩

theorem W_shift (x L : ℕ) (hL : 1 ≤ L) : W (x + 1020) L = W x L := by
  unfold W
  rw [show x + 1020 + L - 1 = (x + L - 1) + 1020 by omega, ← Finset.map_add_right_Icc,
    Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro n _
  show gB (n + 1020) = true ↔ gB n = true
  rw [gB_shift]

theorem W_period (x k L : ℕ) (hL : 1 ≤ L) : W (x + 1020 * k) L = W x L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x + 1020 * (k + 1) = (x + 1020 * k) + 1020 by ring, W_shift _ _ hL, ih]

theorem W_mod (a L : ℕ) (hL : 1 ≤ L) : W a L = W (a % 1020) L := by
  conv_lhs => rw [← Nat.mod_add_div a 1020]
  exact W_period _ _ _ hL

theorem W_mono (x L M : ℕ) (h : L ≤ M) : W x L ≤ W x M := by
  unfold W
  apply card_le_card
  apply Finset.filter_subset_filter
  apply Finset.Icc_subset_Icc le_rfl
  omega

theorem chk49 : ∀ r < 1020, W r 49 ≤ 14 :=
  chk_of 49 14 (by norm_num) (by decide +kernel)
theorem chk53 : ∀ r < 1020, W r 53 ≤ 15 :=
  chk_of 53 15 (by norm_num) (by decide +kernel)
theorem chk54 : ∀ r < 1020, W r 54 ≤ 16 :=
  chk_of 54 16 (by norm_num) (by decide +kernel)
theorem chk64 : ∀ r < 1020, W r 64 ≤ 17 :=
  chk_of 64 17 (by norm_num) (by decide +kernel)
theorem chk67 : ∀ r < 1020, W r 67 ≤ 18 :=
  chk_of 67 18 (by norm_num) (by decide +kernel)
theorem chk72 : ∀ r < 1020, W r 72 ≤ 19 :=
  chk_of 72 19 (by norm_num) (by decide +kernel)
theorem chk75 : ∀ r < 1020, W r 75 ≤ 20 :=
  chk_of 75 20 (by norm_num) (by decide +kernel)
theorem chk79 : ∀ r < 1020, W r 79 ≤ 21 :=
  chk_of 79 21 (by norm_num) (by decide +kernel)
theorem chk83 : ∀ r < 1020, W r 83 ≤ 22 :=
  chk_of 83 22 (by norm_num) (by decide +kernel)

theorem c49 : C 1 49 = 14 := by decide +kernel

def PS : Finset ℕ := {51, 54, 55, 67, 70, 75, 79, 82}

theorem PS_prime : ∀ n ∈ PS, (fv n).Prime := by
  intro n hn
  simp only [PS, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [fv]

theorem C_ge (L : ℕ) (hL : 49 ≤ L) :
    14 + ((Icc 50 L).filter (fun n => n ∈ PS)).card ≤ C 1 L := by
  have e := OMA.R_mo_388795_R1.prefix_add 49 (L - 49)
  rw [show 49 + (L - 49) = L by omega, c49] at e
  rw [e]
  have : ((Icc 50 L).filter (fun n => n ∈ PS)).card ≤ C (49 + 1) L := by
    unfold C
    apply card_le_card
    intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨hn.1, PS_prime n hn.2⟩
  omega

theorem bound (a L M c : ℕ) (ha : 50 ≤ a) (hL : 1 ≤ L) (hLM : L ≤ M)
    (hchk : ∀ r < 1020, W r M ≤ c) (hc : c ≤ C 1 L) : C a (a + L - 1) ≤ C 1 L := by
  have h1 := C_le_W a L ha
  have h2 := W_mono (a % 1020) L M hLM
  have h3 := hchk (a % 1020) (Nat.mod_lt _ (by norm_num))
  rw [W_mod a L hL] at h1
  omega

end P21M

open OMA.S_mo_388795 in
theorem OMA.solution : OMA.R_mo_388795_R1_H2_R1.H1 := by
  intro a L ha hL
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hL
  have key : ∀ M c, (∀ r < 1020, P21M.W r M ≤ c) → L ≤ M → 49 ≤ L → c ≤ 14 + ((Finset.Icc 50 L).filter (fun n => n ∈ P21M.PS)).card → C a (a + L - 1) ≤ C 1 L := by
    intro M c hchk hLM h49 hcc
    exact P21M.bound a L M c ha (by omega) hLM hchk (le_trans hcc (P21M.C_ge L h49))
  rcases hL with ((h | h | h | h | h | h) | h) | h
  · subst h; exact key 49 14 P21M.chk49 (by norm_num) (by norm_num) (by decide)
  · subst h; exact key 67 18 P21M.chk67 (by norm_num) (by norm_num) (by decide)
  · subst h; exact key 75 20 P21M.chk75 (by norm_num) (by norm_num) (by decide)
  · subst h; exact key 79 21 P21M.chk79 (by norm_num) (by norm_num) (by decide)
  · subst h; exact key 83 22 P21M.chk83 (by norm_num) (by norm_num) (by decide)
  · subst h; exact key 83 22 P21M.chk83 (by norm_num) (by norm_num) (by decide)
  · obtain ⟨h1, h2⟩ := h
    interval_cases L
    · exact key 53 15 P21M.chk53 (by norm_num) (by norm_num) (by decide)
    · exact key 53 15 P21M.chk53 (by norm_num) (by norm_num) (by decide)
    · exact key 53 15 P21M.chk53 (by norm_num) (by norm_num) (by decide)
    · exact key 54 16 P21M.chk54 (by norm_num) (by norm_num) (by decide)
    · exact key 64 17 P21M.chk64 (by norm_num) (by norm_num) (by decide)
    · exact key 64 17 P21M.chk64 (by norm_num) (by norm_num) (by decide)
    · exact key 64 17 P21M.chk64 (by norm_num) (by norm_num) (by decide)
    · exact key 64 17 P21M.chk64 (by norm_num) (by norm_num) (by decide)
    · exact key 64 17 P21M.chk64 (by norm_num) (by norm_num) (by decide)
    · exact key 64 17 P21M.chk64 (by norm_num) (by norm_num) (by decide)
    · exact key 64 17 P21M.chk64 (by norm_num) (by norm_num) (by decide)
    · exact key 64 17 P21M.chk64 (by norm_num) (by norm_num) (by decide)
    · exact key 64 17 P21M.chk64 (by norm_num) (by norm_num) (by decide)
    · exact key 64 17 P21M.chk64 (by norm_num) (by norm_num) (by decide)
  · obtain ⟨h1, h2⟩ := h
    interval_cases L
    · exact key 72 19 P21M.chk72 (by norm_num) (by norm_num) (by decide)
    · exact key 72 19 P21M.chk72 (by norm_num) (by norm_num) (by decide)
    · exact key 72 19 P21M.chk72 (by norm_num) (by norm_num) (by decide)
