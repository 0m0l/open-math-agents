import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1

open Finset OMA.S_mse_3206134

def pr : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, a, d => pr k a d * (a + k * d)

theorem pr_eq (n a d : ℕ) : pr n a d = ∏ i ∈ range n, (a + i * d) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, ← ih]; rfl

theorem pr_mono (n d : ℕ) {a b : ℕ} (h : a ≤ b) : pr n a d ≤ pr n b d := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Nat.mul_le_mul ih (Nat.add_le_add_right h _)

theorem pow_le_pr (n a d : ℕ) : a ^ n ≤ pr n a d := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ]; exact Nat.mul_le_mul ih (Nat.le_add_right _ _)

/-- The outer `f` digit pairs of `P`, read as an `L`-digit numeral, agree. -/
def out (P L : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 => out P L f && Nat.beq (P / 10 ^ f % 10) (P / 10 ^ (L - 1 - f) % 10)

theorem digit_symm {P L i : ℕ} (hpal : IsPalindrome P) (hL : (Nat.digits 10 P).length = L)
    (hi : i < L) : P / 10 ^ i % 10 = P / 10 ^ (L - 1 - i) % 10 := by
  rw [← Nat.getD_digits P i (by decide), ← Nat.getD_digits P (L - 1 - i) (by decide)]
  unfold IsPalindrome at hpal
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have h := List.getElem_reverse (l := Nat.digits 10 P) (i := i) (by simpa using by omega)
  simp only [hpal, hL] at h
  exact h

theorem out_true {P L : ℕ} (hpal : IsPalindrome P) (hL : (Nat.digits 10 P).length = L) :
    ∀ f, f ≤ L → out P L f = true
  | 0, _ => rfl
  | f + 1, hf => by
    rw [out, out_true hpal hL f (by omega), Bool.true_and, Nat.beq_eq]
    exact digit_symm hpal hL (by omega)

/-- One-term test: the second digit pair first, then the outer eight pairs. -/
def tst (P L2 L : ℕ) : Bool :=
  cond (Nat.beq (Nat.mod (Nat.div P 10) 10) (Nat.mod (Nat.div P L2) 10)) (!(out P L 8)) true

theorem tst_false {P L : ℕ} (hL8 : 8 ≤ L) (hpal : IsPalindrome P)
    (hL : (Nat.digits 10 P).length = L) : tst P (10 ^ (L - 2)) L = false := by
  have h := digit_symm hpal hL (show 1 < L by omega)
  rw [pow_one, show L - 1 - 1 = L - 2 by omega] at h
  have hb : Nat.beq (Nat.mod (Nat.div P 10) 10) (Nat.mod (Nat.div P (10 ^ (L - 2))) 10) = true :=
    Nat.beq_eq.mpr h
  rw [tst, hb, cond_true, out_true hpal hL 8 hL8]
  rfl

/-- `t` holds on `[s, s + len)`. -/
def allb (t : ℕ → Bool) (s len : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => cond (t (Nat.add s k)) ih false) len

theorem allb_sound {t : ℕ → Bool} {s i : ℕ} :
    ∀ len, allb t s len = true → s ≤ i → i < s + len → t i = true
  | 0, _, h1, h2 => by omega
  | k + 1, h, h1, h2 => by
    change cond (t (s + k)) (allb t s k) false = true at h
    cases ht : t (s + k) with
    | false => rw [ht] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [ht] at h
      by_cases hc : i = s + k
      · rw [hc]; exact ht
      · exact allb_sound k h h1 (by omega)

/-- First terms `r + 5 * i` in `[s, e)`, only when the last digit can be `c`. -/
def resb (g : ℕ → ℕ) (n L c s e r : ℕ) : Bool :=
  cond (Nat.beq (r ^ n % 5) (c % 5))
    (allb (fun i => tst (g (Nat.add r (Nat.mul 5 i))) (10 ^ (L - 2)) L) ((s + 4 - r) / 5)
      ((e + 4 - r) / 5 - (s + 4 - r) / 5)) true

/-- Certificate for the products with `L` digits and leading digit `c`. -/
def cell (g : ℕ → ℕ) (n d L c s e : ℕ) : Bool :=
  ((Nat.ble s 1 || Nat.ble (g (s - 1) + 1) (c * 10 ^ (L - 1))) &&
    (Nat.ble ((c + 1) * 10 ^ (L - 1)) (g e) || Nat.ble (((n - 1) * d - 1) ^ 2 + 1) (4 * e))) &&
  ((resb g n L c s e 1 && resb g n L c s e 2) && (resb g n L c s e 3 && resb g n L c s e 4))

theorem resb_sound {g : ℕ → ℕ} {n L c s e a : ℕ} (hL8 : 8 ≤ L) (hr : a ^ n % 5 = c % 5)
    (hs : s ≤ a) (he : a < e) (hlen : (Nat.digits 10 (g a)).length = L)
    (hpal : IsPalindrome (g a)) : resb g n L c s e (a % 5) = false := by
  rw [Nat.pow_mod] at hr
  have hb : Nat.beq ((a % 5) ^ n % 5) (c % 5) = true := Nat.beq_eq.mpr hr
  rw [resb, hb, cond_true]
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have h := allb_sound (i := a / 5) _ hc (by omega) (by omega)
  have ha : Nat.add (a % 5) (Nat.mul 5 (a / 5)) = a := Nat.mod_add_div a 5
  beta_reduce at h
  rw [ha, tst_false hL8 hpal hlen] at h
  exact Bool.false_ne_true h

theorem cell_sound {g : ℕ → ℕ} {n d L c s e a : ℕ} (hg : ∀ a, g a = pr n a d)
    (h : cell g n d L c s e = true) (hL8 : 8 ≤ L) (ha : 1 ≤ a) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((n - 1) * d - 1) ^ 2) (hr : a ^ n % 5 = c % 5)
    (hlo : c * 10 ^ (L - 1) ≤ pr n a d) (hhi : pr n a d < (c + 1) * 10 ^ (L - 1))
    (hlen : (Nat.digits 10 (pr n a d)).length = L) : ¬ IsPalindrome (pr n a d) := by
  intro hpal
  rw [cell, hg, hg] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, ⟨r1, r2⟩, r3, r4⟩ := h
  have hs : s ≤ a := by
    by_contra hc
    rcases h1 with h1 | h1
    · have h1 := Nat.le_of_ble_eq_true h1
      omega
    · have h1 := Nat.le_of_ble_eq_true h1
      have := pr_mono n d (show a ≤ s - 1 by omega)
      omega
  have he : a < e := by
    by_contra hc
    rcases h2 with h2 | h2
    · have h2 := Nat.le_of_ble_eq_true h2
      have := pr_mono n d (show e ≤ a by omega)
      omega
    · have h2 := Nat.le_of_ble_eq_true h2
      omega
  rw [← hg] at hlen hpal
  have h0 := resb_sound hL8 hr hs he hlen hpal
  have h5 : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  rcases h5 with h5 | h5 | h5 | h5 <;> rw [h5] at h0
  · exact Bool.false_ne_true (h0.symm.trans r1)
  · exact Bool.false_ne_true (h0.symm.trans r2)
  · exact Bool.false_ne_true (h0.symm.trans r3)
  · exact Bool.false_ne_true (h0.symm.trans r4)

/-- One step `d`: the cells `(L, c)` read their bounds from the base `2 ^ 28` digits of `w`. -/
def rowb (g : ℕ → ℕ) (n d : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (L, c) :: t, w =>
    cell g n d L c (w % 65536 + 1) (w % 65536 + 1 + w / 65536 % 4096) &&
      rowb g n d t (w / 268435456)

theorem rowb_sound {g : ℕ → ℕ} {n d : ℕ} : ∀ (cl : List (ℕ × ℕ)) (w : ℕ), rowb g n d cl w = true →
    ∀ L c, (L, c) ∈ cl → ∃ s e, cell g n d L c s e = true
  | [], _, _, _, _, hm => absurd hm List.not_mem_nil
  | (L', c') :: t, w, h, L, c, hm => by
    rw [rowb, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      exact ⟨_, _, h.1⟩
    · exact rowb_sound t _ h.2 L c hm

/-- The steps `d0, d0 + 10, ...`. -/
def run (g : ℕ → ℕ → ℕ) (n : ℕ) (cl : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | d0, (d, w) :: t => Nat.beq d d0 && (rowb (g d) n d cl w && run g n cl (d + 10) t)

theorem run_sound {g : ℕ → ℕ → ℕ} {n : ℕ} {cl : List (ℕ × ℕ)} :
    ∀ (C : List (ℕ × ℕ)) (d0 k : ℕ), run g n cl d0 C = true → k < C.length →
      ∃ w, rowb (g (d0 + 10 * k)) n (d0 + 10 * k) cl w = true
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | (d, w) :: t, d0, k, h, hk => by
    rw [run, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨e1, h3, h4⟩ := h
    have e1 := Nat.eq_of_beq_eq_true e1
    subst e1
    cases k with
    | zero => exact ⟨w, h3⟩
    | succ k =>
      rw [List.length_cons] at hk
      rw [show d + 10 * (k + 1) = d + 10 + 10 * k by omega]
      exact run_sound t (d + 10) k h4 (by omega)

/-- `cl` has every pair (digit count, leading digit) that the residues modulo five permit. -/
def Cov (n E D : ℕ) (cl : List (ℕ × ℕ)) : Prop :=
  ∀ i < D, ∀ c ∈ [2, 4, 6, 8], ∀ r ∈ [1, 2, 3, 4], r ^ n % 5 = c % 5 → (E + 1 + i, c) ∈ cl

theorem fin_sound {g : ℕ → ℕ → ℕ} {n E D a d w : ℕ} {cl : List (ℕ × ℕ)}
    (hg : ∀ d a, g d a = pr n a d) (hcov : Cov n E D cl) (h : rowb (g d) n d cl w = true)
    (hE : 8 ≤ E) (hn : 2 ≤ n) (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((n - 1) * d - 1) ^ 2)
    (h1 : 10 ^ E ≤ pr n a d) (h2 : pr n a d < 10 ^ (E + D)) : ¬ IsPalindrome (pr n a d) := by
  intro hpal
  have hP : 0 < pr n a d := lt_of_lt_of_le (by positivity) h1
  have hp2 : pr n a d % 2 = 0 := by
    rw [pr_eq]; exact OMA.R_mse_3206134_R1_H2_R1.prod_even_of_odd_step hn (by omega)
  have hp5 : pr n a d % 5 = a ^ n % 5 := by
    rw [pr_eq]; exact OMA.R_mse_3206134_R1_H2_R1.prod_mod_five n a d (by omega)
  have hc := OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1.last_digit_cases ha5 hp2 hp5
  have hlead := OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1.leading_eq_last hP hpal
  have u1 := (Nat.digits_length_le_iff (by decide : 1 < 10) (pr n a d) (k := E + D)).2 h2
  have u2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) (pr n a d) (k := E)).2 h1
  generalize hL : (Nat.digits 10 (pr n a d)).length = L at hlead u1 u2
  generalize hcc : pr n a d % 10 = c at hc hlead
  have hr : a ^ n % 5 = c % 5 := by omega
  have hmem : (L, c) ∈ cl := by
    have h5 := hcov (L - E - 1) (by omega) c (by simpa using hc) (a % 5)
      (by have : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
          simpa using this) (by rw [← Nat.pow_mod]; exact hr)
    rwa [show E + 1 + (L - E - 1) = L by omega] at h5
  obtain ⟨s, e, hcell⟩ := rowb_sound cl w h L c hmem
  have hlo : c * 10 ^ (L - 1) ≤ pr n a d := by
    rw [← hlead]; exact Nat.div_mul_le_self _ _
  have hhi : pr n a d < (c + 1) * 10 ^ (L - 1) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  exact cell_sound (hg d) hcell (by omega) ha ha5 hw hr hlo hhi hL hpal

theorem pr_mono_d (n a : ℕ) {d e : ℕ} (h : d ≤ e) : pr n a d ≤ pr n a e := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Nat.mul_le_mul ih (Nat.add_le_add_left (Nat.mul_le_mul_left n h) a)

theorem pr_mono_n {m n : ℕ} (a d : ℕ) (ha : 1 ≤ a) (h : m ≤ n) : pr m a d ≤ pr n a d := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem step_lt {n a d e B : ℕ} (ha : 1 ≤ a) (hB : B ≤ pr n 1 e) (h : pr n a d < B) : d < e := by
  by_contra hc
  have h1 := (pr_mono_d n 1 (not_lt.mp hc)).trans (pr_mono n d ha)
  omega

def g6 (d a : ℕ) : ℕ := (((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))

theorem e6 (d a : ℕ) : g6 d a = pr 6 a d := by
  change _ = ((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl6 : List (ℕ × ℕ) := [(28, 4), (28, 6)]

theorem cov6 : Cov 6 27 1 cl6 := by
  unfold Cov cl6
  decide +kernel

private def c6_0 : run g6 6 cl6 5 [(5, 0x900000090),
  (15, 0x5590000559),
  (25, 0xf040000f04),
  (35, 0x1d910001d91),
  (45, 0x31000003100),
  (55, 0x49510004951),
  (65, 0x66840006684),
  (75, 0x88990008899),
  (85, 0x455a5af5e69acd),
  (95, 0x455a5965e59ab5),
  (105, 0x455a57d5e59a9c),
  (115, 0x456a5645e59a83),
  (125, 0x456a54b5e59a6a)] = true := by
  decide +kernel

private def c6_1 : run g6 6 cl6 135 [(135, 0x456a5325e59a51),
  (145, 0x456a5195e69a38),
  (155, 0x455a5015e69a1f),
  (165, 0x455a4e85e69a06),
  (175, 0x455a4cf5e699ed)] = true := by
  decide +kernel

private def c6_2 : run g6 6 cl6 185 [(185, 0x455a4b65e699d4),
  (195, 0x455a49d5e599bc),
  (205, 0x455a4845e599a3),
  (215, 0x456a46b5e5998a),
  (225, 0x456a4525e69971)] = true := by
  decide +kernel

private def c6_3 : run g6 6 cl6 235 [(235, 0x455a43a5e69958),
  (245, 0x455a4215e6993f),
  (255, 0x455a4085e59927),
  (265, 0x455a3ef5e5990e),
  (275, 0x456a3d65e698f5)] = true := by
  decide +kernel

private def c6_4 : run g6 6 cl6 285 [(285, 0x456a3bd5e698dc),
  (295, 0x455a3a55e698c3),
  (305, 0x455a38c5e598ab),
  (315, 0x455a3735e59892),
  (325, 0x456a35a5e69879)] = true := by
  decide +kernel

private def c6_5 : run g6 6 cl6 335 [(335, 0x455a3425e69860),
  (345, 0x455a3295e59848),
  (355, 0x455a3105e5982f),
  (365, 0x456a2f75e69816),
  (375, 0x455a2df5e697fd)] = true := by
  decide +kernel

private def c6_6 : run g6 6 cl6 385 [(385, 0x455a2c65e597e5),
  (395, 0x455a2ad5e597cc),
  (405, 0x456a2945e697b3),
  (415, 0x455a27c5e5979b),
  (425, 0x455a2635e59782)] = true := by
  decide +kernel

private def c6_7 : run g6 6 cl6 435 [(435, 0x455a24a5e69769),
  (445, 0x456a2315e69750),
  (455, 0x455a2195e59738),
  (465, 0x455a2005e5971f),
  (475, 0x456a1e75e69706)] = true := by
  decide +kernel

private def c6_8 : run g6 6 cl6 485 [(485, 0x455a1cf5e596ee),
  (495, 0x455a1b65e596d5),
  (505, 0x456a19d5e596bd),
  (515, 0x455a1855e596a4),
  (525, 0x455a16c5e6968b)] = true := by
  decide +kernel

private def c6_9 : run g6 6 cl6 535 [(535, 0x456a1535e59673),
  (545, 0x455a13b5e5965a),
  (555, 0x455a1225e69641),
  (565, 0x455a10a5e59629),
  (575, 0x455a0f15e69610)] = true := by
  decide +kernel

private def c6_10 : run g6 6 cl6 585 [(585, 0x455a0d85e595f8),
  (595, 0x455a0c05e595df),
  (605, 0x455a0a75e595c7),
  (615, 0x455a08f5e595ae),
  (625, 0x455a0765e59596)] = true := by
  decide +kernel

private def c6_11 : run g6 6 cl6 635 [(635, 0x456a05d5e5957d),
  (645, 0x455a0455e69564),
  (655, 0x455a02c5e5954c),
  (665, 0x455a0145e59533),
  (675, 0x4559ffb5e5951b)] = true := by
  decide +kernel

private def c6_12 : run g6 6 cl6 685 [(685, 0x4559fe35e59502),
  (695, 0x4559fca5e594ea),
  (705, 0x4559fb25e594d1),
  (715, 0x4559f995e594b9),
  (725, 0x4559f815e594a0)] = true := by
  decide +kernel

private def c6_13 : run g6 6 cl6 735 [(735, 0x4559f685e59488),
  (745, 0x4559f505e49470),
  (755, 0x4559f375e59457),
  (765, 0x4559f1f5e4943f),
  (775, 0x4559f065e59426)] = true := by
  decide +kernel

private def c6_14 : run g6 6 cl6 785 [(785, 0x4559eee5e5940e),
  (795, 0x4559ed55e593f5),
  (805, 0x4559ebd5e593dd),
  (815, 0x4559ea45e493c5),
  (825, 0x4559e8c5e593ac)] = true := by
  decide +kernel

private def c6_15 : run g6 6 cl6 835 [(835, 0x4549e745e49394),
  (845, 0x4559e5b5e5937b),
  (855, 0x4549e435e59363),
  (865, 0x4559e2a5e4934b),
  (875, 0x4559e125e59332)] = true := by
  decide +kernel

private def c6_16 : run g6 6 cl6 885 [(885, 0x4559df95e4931a),
  (895, 0x4559de15e49302),
  (905, 0x4549dc95e592e9),
  (915, 0x4559db05e492d1),
  (925, 0x4559d985e492b9)] = true := by
  decide +kernel

private def c6_17 : run g6 6 cl6 935 [(935, 0x4549d805e592a0),
  (945, 0x4559d675e49288),
  (955, 0x4549d4f5e49270),
  (965, 0x4549d375e59257),
  (975, 0x4559d1e5e4923f)] = true := by
  decide +kernel

private def c6_18 : run g6 6 cl6 985 [(985, 0x4549d065e49227),
  (995, 0x4549cee5e5920e),
  (1005, 0x4559cd55e491f6),
  (1015, 0x4549cbd5e491de),
  (1025, 0x4549ca55e491c6)] = true := by
  decide +kernel

private def c6_19 : run g6 6 cl6 1035 [(1035, 0x4559c8c5e591ad),
  (1045, 0x4549c745e49195),
  (1055, 0x4549c5c5e4917d),
  (1065, 0x4549c445e49165),
  (1075, 0x4559c2b5e4914d)] = true := by
  decide +kernel

private def c6_20 : run g6 6 cl6 1085 [(1085, 0x4549c135e49134),
  (1095, 0x4549bfb5e4911c),
  (1105, 0x4559be25e49104),
  (1115, 0x4559bca5e490ec),
  (1125, 0x4549bb25e490d4)] = true := by
  decide +kernel

private def c6_21 : run g6 6 cl6 1135 [(1135, 0x4549b9a5e490bb),
  (1145, 0x4549b825e490a3),
  (1155, 0x4559b695e4908b),
  (1165, 0x4549b515e49073),
  (1175, 0x4549b395e4905b)] = true := by
  decide +kernel

private def c6_22 : run g6 6 cl6 1185 [(1185, 0x4549b215e39043),
  (1195, 0x4549b095e4902a),
  (1205, 0x4549af05e49012),
  (1215, 0x4549ad85e48ffa),
  (1225, 0x4549ac05e48fe2)] = true := by
  decide +kernel

private def c6_23 : run g6 6 cl6 1235 [(1235, 0x4549aa85e48fca),
  (1245, 0x4549a905e48fb2),
  (1255, 0x4549a785e38f9a),
  (1265, 0x4549a5f5e38f82),
  (1275, 0x4549a475e38f6a)] = true := by
  decide +kernel

private def c6_24 : run g6 6 cl6 1285 [(1285, 0x4549a2f5e38f52),
  (1295, 0x4549a175e38f3a),
  (1305, 0x45499ff5e38f22),
  (1315, 0x45499e75e38f0a),
  (1325, 0x45499cf5e48ef1)] = true := by
  decide +kernel

private def c6_25 : run g6 6 cl6 1335 [(1335, 0x45499b75e48ed9),
  (1345, 0x453999f5e48ec1),
  (1355, 0x45399875e48ea9),
  (1365, 0x454996e5e48e91),
  (1375, 0x45499565e48e79)] = true := by
  decide +kernel

private def c6_26 : run g6 6 cl6 1385 [(1385, 0x454993e5e48e61),
  (1395, 0x45499265e48e49),
  (1405, 0x454990e5e38e31),
  (1415, 0x45498f65e28e1a),
  (1425, 0x45498de5e28e02)] = true := by
  decide +kernel

private def c6_27 : run g6 6 cl6 1435 [(1435, 0x45498c65e38dea),
  (1445, 0x45498ae5e38dd2),
  (1455, 0x45498965e38dba),
  (1465, 0x454987e5e38da2),
  (1475, 0x45498665e38d8a)] = true := by
  decide +kernel

private def c6_28 : run g6 6 cl6 1485 [(1485, 0x454984e5e38d72),
  (1495, 0x45498365e38d5a),
  (1505, 0x454981e5e38d42),
  (1515, 0x45498065e38d2a),
  (1525, 0x45497ee5e38d12)] = true := by
  decide +kernel

private def c6_29 : run g6 6 cl6 1535 [(1535, 0x45497d65e38cfa),
  (1545, 0x45497be5e28ce3),
  (1555, 0x45497a65e28ccb),
  (1565, 0x453978f5e28cb3),
  (1575, 0x45397775e28c9b)] = true := by
  decide +kernel

private def c6_30 : run g6 6 cl6 1585 [(1585, 0x453975f5e28c83),
  (1595, 0x45397475e38c6b),
  (1605, 0x453972f5e28c54),
  (1615, 0x45397175e28c3c),
  (1625, 0x45396ff5e28c24)] = true := by
  decide +kernel

private def c6_31 : run g6 6 cl6 1635 [(1635, 0x45396e75e28c0c),
  (1645, 0x45396cf5e28bf4),
  (1655, 0x45396b75e28bdd),
  (1665, 0x45396a05e28bc5),
  (1675, 0x45396885e28bad)] = true := by
  decide +kernel

private def c6_32 : run g6 6 cl6 1685 [(1685, 0x45396705e28b95),
  (1695, 0x45396585e28b7d),
  (1705, 0x45396405e18b66),
  (1715, 0x45396285e28b4e),
  (1725, 0x45296115e28b36)] = true := by
  decide +kernel

private def c6_33 : run g6 6 cl6 1735 [(1735, 0x45295f95e28b1e),
  (1745, 0x45395e15e18b07),
  (1755, 0x45395c95e28aef),
  (1765, 0x45395b15e28ad7),
  (1775, 0x452959a5e18ac0)] = true := by
  decide +kernel

private def c6_34 : run g6 6 cl6 1785 [(1785, 0x45295825e18aa8),
  (1795, 0x453956a5e28a90),
  (1805, 0x45395525e18a79),
  (1815, 0x453953a5e18a61),
  (1825, 0x45295235e18a49)] = true := by
  decide +kernel

private def c6_35 : run g6 6 cl6 1835 [(1835, 0x452950b5e18a32),
  (1845, 0x45394f35e18a1a),
  (1855, 0x45394db5e18a02),
  (1865, 0x45294c45e189eb),
  (1875, 0x45294ac5e189d3)] = true := by
  decide +kernel

private def c6_36 : run g6 6 cl6 1885 [(1885, 0x45394945e189bb),
  (1895, 0x452947d5e189a4),
  (1905, 0x45294655e1898c),
  (1915, 0x452944d5e08975),
  (1925, 0x45294365e1895d)] = true := by
  decide +kernel

private def c6_37 : run g6 6 cl6 1935 [(1935, 0x452941e5e18945),
  (1945, 0x45294065e0892e),
  (1955, 0x45293ef5e18916),
  (1965, 0x45293d75e088ff),
  (1975, 0x45293bf5e188e7)] = true := by
  decide +kernel

private def c6_38 : run g6 6 cl6 1985 [(1985, 0x45293a85e088d0),
  (1995, 0x45293905e088b8),
  (2005, 0x45293785e188a0),
  (2015, 0x45293615e08889),
  (2025, 0x45293495e18871)] = true := by
  decide +kernel

private def c6_39 : run g6 6 cl6 2035 [(2035, 0x45293315e0885a),
  (2045, 0x452931a5e08842),
  (2055, 0x45293025e0882b),
  (2065, 0x45192eb5e08813),
  (2075, 0x45292d35e087fc)] = true := by
  decide +kernel

private def c6_40 : run g6 6 cl6 2085 [(2085, 0x45192bc5e087e4),
  (2095, 0x45292a45e087cd),
  (2105, 0x452928c5df87b6),
  (2115, 0x45192755e0879e),
  (2125, 0x452925d5df8787)] = true := by
  decide +kernel

private def c6_41 : run g6 6 cl6 2135 [(2135, 0x45192465e0876f),
  (2145, 0x452922e5df8758),
  (2155, 0x45192175e08740),
  (2165, 0x45191ff5df8729),
  (2175, 0x45191e85df8712)] = true := by
  decide +kernel

private def c6_42 : run g6 6 cl6 2185 [(2185, 0x45191d05df86fa),
  (2195, 0x45191b95df86e3),
  (2205, 0x45191a15df86cb),
  (2215, 0x451918a5df86b4),
  (2225, 0x45191725df869d)] = true := by
  decide +kernel

private def c6_43 : run g6 6 cl6 2235 [(2235, 0x451915b5df8685),
  (2245, 0x45191435df866e),
  (2255, 0x451912c5de8657),
  (2265, 0x45191145df863f),
  (2275, 0x45190fd5df8628)] = true := by
  decide +kernel

private def c6_44 : run g6 6 cl6 2285 [(2285, 0x45190e55de8611),
  (2295, 0x45190ce5df85f9),
  (2305, 0x45090b75de85e2),
  (2315, 0x451909f5de85cb),
  (2325, 0x45090885df85b3)] = true := by
  decide +kernel

private def c6_45 : run g6 6 cl6 2335 [(2335, 0x45190705de859c),
  (2345, 0x45190595de8585),
  (2355, 0x45090425df856d),
  (2365, 0x451902a5de8556),
  (2375, 0x45090135de853f)] = true := by
  decide +kernel

private def c6_46 : run g6 6 cl6 2385 [(2385, 0x4508ffc5de8528),
  (2395, 0x4518fe45de8510),
  (2405, 0x4508fcd5de84f9),
  (2415, 0x4518fb55de84e2),
  (2425, 0x4508f9e5dd84cb)] = true := by
  decide +kernel

private def c6_47 : run g6 6 cl6 2435 [(2435, 0x4508f875dd84b4),
  (2445, 0x4518f6f5de849c),
  (2455, 0x4508f585de8485),
  (2465, 0x4508f415dd846e),
  (2475, 0x4518f295dd8457)] = true := by
  decide +kernel

private def c6_48 : run g6 6 cl6 2485 [(2485, 0x4508f125dd8440),
  (2495, 0x4508efb5de8428),
  (2505, 0x4508ee45dd8411),
  (2515, 0x4508ecc5dd83fa),
  (2525, 0x4508eb55dd83e3)] = true := by
  decide +kernel

private def c6_49 : run g6 6 cl6 2535 [(2535, 0x4508e9e5dd83cc),
  (2545, 0x44f8e875dd83b5),
  (2555, 0x4508e6f5dd839d),
  (2565, 0x4508e585dd8386),
  (2575, 0x44f8e415dd836f)] = true := by
  decide +kernel

private def c6_50 : run g6 6 cl6 2585 [(2585, 0x44f8e2a5dd8358),
  (2595, 0x4508e125dd8341),
  (2605, 0x4508dfb5dc832a),
  (2615, 0x44f8de45dc8313),
  (2625, 0x44f8dcd5dc82fc)] = true := by
  decide +kernel

private def c6_51 : run g6 6 cl6 2635 [(2635, 0x44f8db65dc82e5),
  (2645, 0x4508d9e5dc82ce),
  (2655, 0x44f8d875dc82b7),
  (2665, 0x44f8d705dc82a0),
  (2675, 0x44f8d595dc8289)] = true := by
  decide +kernel

private def c6_52 : run g6 6 cl6 2685 [(2685, 0x44f8d425dc8271),
  (2695, 0x44f8d2b5dc825a),
  (2705, 0x44f8d135dc8243),
  (2715, 0x44f8cfc5dc822c),
  (2725, 0x44f8ce55dc8215)] = true := by
  decide +kernel

private def c6_53 : run g6 6 cl6 2735 [(2735, 0x44f8cce5dc81fe),
  (2745, 0x44f8cb75dc81e7),
  (2755, 0x44e8ca05dc81d0),
  (2765, 0x44e8c895dc81b9),
  (2775, 0x44e8c725db81a3)] = true := by
  decide +kernel

private def c6_54 : run g6 6 cl6 2785 [(2785, 0x44f8c5a5db818c),
  (2795, 0x44f8c435db8175),
  (2805, 0x44f8c2c5db815e),
  (2815, 0x44f8c155db8147),
  (2825, 0x44f8bfe5db8130)] = true := by
  decide +kernel

private def c6_55 : run g6 6 cl6 2835 [(2835, 0x44e8be75db8119),
  (2845, 0x44e8bd05db8102),
  (2855, 0x44e8bb95db80eb),
  (2865, 0x44e8ba25db80d4),
  (2875, 0x44e8b8b5db80bd)] = true := by
  decide +kernel

private def c6_56 : run g6 6 cl6 2885 [(2885, 0x44e8b745db80a6),
  (2895, 0x44e8b5d5da8090),
  (2905, 0x44e8b465da8079),
  (2915, 0x44e8b2f5da8062),
  (2925, 0x44e8b185da804b)] = true := by
  decide +kernel

private def c6_57 : run g6 6 cl6 2935 [(2935, 0x44e8b015da8034),
  (2945, 0x44e8aea5da801d),
  (2955, 0x44e8ad35da8006),
  (2965, 0x44e8abc5d97ff0),
  (2975, 0x44e8aa55da7fd9)] = true := by
  decide +kernel

private def c6_58 : run g6 6 cl6 2985 [(2985, 0x44e8a8e5da7fc2),
  (2995, 0x44e8a775da7fab),
  (3005, 0x44e8a605da7f94),
  (3015, 0x44e8a495d97f7e),
  (3025, 0x44e8a325d97f67)] = true := by
  decide +kernel

private def c6_59 : run g6 6 cl6 3035 [(3035, 0x44e8a1b5d97f50),
  (3045, 0x44e8a045d97f39),
  (3055, 0x44d89ee5da7f22),
  (3065, 0x44d89d75d97f0c),
  (3075, 0x44d89c05d97ef5)] = true := by
  decide +kernel

private def c6_60 : run g6 6 cl6 3085 [(3085, 0x44d89a95d97ede),
  (3095, 0x44d89925d87ec8),
  (3105, 0x44d897b5d97eb1),
  (3115, 0x44d89645d97e9a),
  (3125, 0x44d894d5d97e83)] = true := by
  decide +kernel

private def c6_61 : run g6 6 cl6 3135 [(3135, 0x44c89375d87e6d),
  (3145, 0x44c89205d87e56),
  (3155, 0x44d89095d97e3f),
  (3165, 0x44d88f25d87e29),
  (3175, 0x44d88db5d87e12)] = true := by
  decide +kernel

private def c6_62 : run g6 6 cl6 3185 [(3185, 0x44d88c45d87dfb),
  (3195, 0x44c88ae5d87de5),
  (3205, 0x44c88975d87dce),
  (3215, 0x44c88805d87db7),
  (3225, 0x44c88695d77da1)] = true := by
  decide +kernel

private def c6_63 : run g6 6 cl6 3235 [(3235, 0x44d88525d87d8a),
  (3245, 0x44c883c5d87d73),
  (3255, 0x44c88255d77d5d),
  (3265, 0x44c880e5d87d46),
  (3275, 0x44c87f75d77d30)] = true := by
  decide +kernel

private def c6_64 : run g6 6 cl6 3285 [(3285, 0x44c87e15d77d19),
  (3295, 0x44c87ca5d77d03),
  (3305, 0x44c87b35d77cec),
  (3315, 0x44c879c5d77cd5),
  (3325, 0x44b87865d77cbf)] = true := by
  decide +kernel

private def c6_65 : run g6 6 cl6 3335 [(3335, 0x44c876f5d77ca8),
  (3345, 0x44c87585d67c92),
  (3355, 0x44b87425d77c7b),
  (3365, 0x44b872b5d67c65),
  (3375, 0x44c87145d67c4e)] = true := by
  decide +kernel

private def c6_66 : run g6 6 cl6 3385 [(3385, 0x44b86fe5d67c38),
  (3395, 0x44b86e75d67c21),
  (3405, 0x44b86d05d67c0b),
  (3415, 0x44b86ba5d67bf4),
  (3425, 0x44b86a35d67bde)] = true := by
  decide +kernel

private def c6_67 : run g6 6 cl6 3435 [(3435, 0x44b868c5d67bc7),
  (3445, 0x44b86765d57bb1),
  (3455, 0x44b865f5d67b9a),
  (3465, 0x44b86485d57b84),
  (3475, 0x44b86325d67b6d)] = true := by
  decide +kernel

private def c6_68 : run g6 6 cl6 3485 [(3485, 0x44b861b5d57b57),
  (3495, 0x44a86055d67b40),
  (3505, 0x44b85ee5d57b2a),
  (3515, 0x44b85d75d57b14),
  (3525, 0x44a85c15d57afd)] = true := by
  decide +kernel

private def c6_69 : run g6 6 cl6 3535 [(3535, 0x44b85aa5d57ae7),
  (3545, 0x44a85945d57ad0),
  (3555, 0x44a857d5d57aba),
  (3565, 0x44a85675d47aa4),
  (3575, 0x44a85505d57a8d)] = true := by
  decide +kernel

private def c6_70 : run g6 6 cl6 3585 [(3585, 0x44b85395d47a77),
  (3595, 0x44a85235d47a61),
  (3605, 0x44a850c5d47a4a),
  (3615, 0x44a84f65d47a34),
  (3625, 0x44a84df5d37a1e)] = true := by
  decide +kernel

private def c6_71 : run g6 6 cl6 3635 [(3635, 0x44a84c95d47a07),
  (3645, 0x44a84b25d479f1),
  (3655, 0x44a849c5d379db),
  (3665, 0x44a84855d479c4),
  (3675, 0x449846f5d379ae)] = true := by
  decide +kernel

private def c6_72 : run g6 6 cl6 3685 [(3685, 0x44a84585d37998),
  (3695, 0x44984425d47981),
  (3705, 0x449842c5d3796b),
  (3715, 0x44984155d37955),
  (3725, 0x44983ff5d3793f)] = true := by
  decide +kernel

private def c6_73 : run g6 6 cl6 3735 [(3735, 0x44983e85d37928),
  (3745, 0x44983d25d37912),
  (3755, 0x44983bb5d378fc),
  (3765, 0x44983a55d278e6),
  (3775, 0x448838f5d378cf)] = true := by
  decide +kernel

private def c6_74 : run g6 6 cl6 3785 [(3785, 0x44983785d378b9),
  (3795, 0x44983625d278a3),
  (3805, 0x449834b5d2788d),
  (3815, 0x44983355d27877),
  (3825, 0x448831f5d27860)] = true := by
  decide +kernel

private def c6_75 : run g6 6 cl6 3835 [(3835, 0x44983085d2784a),
  (3845, 0x44882f25d27834),
  (3855, 0x44882dc5d1781e),
  (3865, 0x44882c55d17808),
  (3875, 0x44882af5d177f2)] = true := by
  decide +kernel

private def c6_76 : run g6 6 cl6 3885 [(3885, 0x44882995d277db),
  (3895, 0x44882825d177c5),
  (3905, 0x448826c5d177af),
  (3915, 0x44882565d17799),
  (3925, 0x448823f5d17783)] = true := by
  decide +kernel

private def c6_77 : run g6 6 cl6 3935 [(3935, 0x44882295d1776d),
  (3945, 0x44782135d07757),
  (3955, 0x44881fc5d07741),
  (3965, 0x44881e65d0772b),
  (3975, 0x44781d05d07715)] = true := by
  decide +kernel

private def c6_78 : run g6 6 cl6 3985 [(3985, 0x44781ba5d176fe),
  (3995, 0x44881a35d076e8),
  (4005, 0x447818d5d076d2),
  (4015, 0x44781775d076bc),
  (4025, 0x44781615d076a6)] = true := by
  decide +kernel

private def c6_79 : run g6 6 cl6 4035 [(4035, 0x448814a5d07690),
  (4045, 0x44781345d0767a),
  (4055, 0x447811e5d07664),
  (4065, 0x44781085d0764e),
  (4075, 0x44680f25cf7638)] = true := by
  decide +kernel

private def c6_80 : run g6 6 cl6 4085 [(4085, 0x44780db5cf7622),
  (4095, 0x44780c55cf760c),
  (4105, 0x44780af5cf75f6),
  (4115, 0x44680995cf75e0),
  (4125, 0x44680835cf75ca)] = true := by
  decide +kernel

private def c6_81 : run g6 6 cl6 4135 [(4135, 0x446806d5cf75b4),
  (4145, 0x44780565cf759e),
  (4155, 0x44680405cf7588),
  (4165, 0x446802a5ce7573),
  (4175, 0x44680145ce755d)] = true := by
  decide +kernel

private def c6_82 : run g6 6 cl6 4185 [(4185, 0x4467ffe5ce7547),
  (4195, 0x4467fe85ce7531),
  (4205, 0x4457fd25ce751b),
  (4215, 0x4457fbc5ce7505),
  (4225, 0x4467fa55ce74ef)] = true := by
  decide +kernel

private def c6_83 : run g6 6 cl6 4235 [(4235, 0x4467f8f5ce74d9),
  (4245, 0x4467f795ce74c3),
  (4255, 0x4467f635ce74ad),
  (4265, 0x4467f4d5cd7498),
  (4275, 0x4457f375cd7482)] = true := by
  decide +kernel

private def c6_84 : run g6 6 cl6 4285 [(4285, 0x4457f215cd746c),
  (4295, 0x4457f0b5cd7456),
  (4305, 0x4457ef55cd7440),
  (4315, 0x4457edf5cd742a),
  (4325, 0x4457ec95cc7415)] = true := by
  decide +kernel

private def c6_85 : run g6 6 cl6 4335 [(4335, 0x4457eb35cc73ff),
  (4345, 0x4457e9d5cc73e9),
  (4355, 0x4457e875cc73d3),
  (4365, 0x4457e715cc73bd),
  (4375, 0x4447e5b5cb73a8)] = true := by
  decide +kernel

private def c6_86 : run g6 6 cl6 4385 [(4385, 0x4447e455cc7392),
  (4395, 0x4447e2f5cc737c),
  (4405, 0x4447e195cc7366),
  (4415, 0x4447e035cb7351),
  (4425, 0x4447ded5cb733b)] = true := by
  decide +kernel

private def c6_87 : run g6 6 cl6 4435 [(4435, 0x4447dd75cb7325),
  (4445, 0x4447dc15cb730f),
  (4455, 0x4447dab5cb72fa),
  (4465, 0x4447d955cb72e4),
  (4475, 0x4447d7f5cb72ce)] = true := by
  decide +kernel

private def c6_88 : run g6 6 cl6 4485 [(4485, 0x4447d695ca72b9),
  (4495, 0x4437d545ca72a3),
  (4505, 0x4437d3e5ca728d),
  (4515, 0x4437d285ca7278),
  (4525, 0x4437d125ca7262)] = true := by
  decide +kernel

private def c6_89 : run g6 6 cl6 4535 [(4535, 0x4437cfc5ca724c),
  (4545, 0x4437ce65c97237),
  (4555, 0x4437cd05ca7221),
  (4565, 0x4437cba5ca720b),
  (4575, 0x4437ca55c971f6)] = true := by
  decide +kernel

private def c6_90 : run g6 6 cl6 4585 [(4585, 0x4437c8f5c971e0),
  (4595, 0x4437c795c971cb),
  (4605, 0x4437c635c971b5),
  (4615, 0x4437c4d5c9719f),
  (4625, 0x4437c375c8718a)] = true := by
  decide +kernel

private def c6_91 : run g6 6 cl6 4635 [(4635, 0x4427c225c97174),
  (4645, 0x4427c0c5c8715f),
  (4655, 0x4427bf65c87149),
  (4665, 0x4427be05c97133),
  (4675, 0x4437bca5c8711e)] = true := by
  decide +kernel

private def c6_92 : run g6 6 cl6 4685 [(4685, 0x4427bb55c87108),
  (4695, 0x4427b9f5c870f3),
  (4705, 0x4427b895c870dd),
  (4715, 0x4427b735c770c8),
  (4725, 0x4417b5e5c870b2)] = true := by
  decide +kernel

private def c6_93 : run g6 6 cl6 4735 [(4735, 0x4427b485c7709d),
  (4745, 0x4427b325c77087),
  (4755, 0x4427b1c5c77072),
  (4765, 0x4417b075c7705c),
  (4775, 0x4417af15c77047)] = true := by
  decide +kernel

private def c6_94 : run g6 6 cl6 4785 [(4785, 0x4427adb5c77031),
  (4795, 0x4417ac65c6701c),
  (4805, 0x4417ab05c77006),
  (4815, 0x4417a9a5c66ff1),
  (4825, 0x4417a855c66fdc)] = true := by
  decide +kernel

private def c6_95 : run g6 6 cl6 4835 [(4835, 0x4417a6f5c66fc6),
  (4845, 0x4417a595c66fb1),
  (4855, 0x4407a445c66f9b),
  (4865, 0x4417a2e5c56f86),
  (4875, 0x4417a185c56f71)] = true := by
  decide +kernel

private def c6_96 : run g6 6 cl6 4885 [(4885, 0x4407a035c56f5b),
  (4895, 0x44079ed5c56f46),
  (4905, 0x44179d75c56f30),
  (4915, 0x44079c25c56f1b),
  (4925, 0x44079ac5c46f06)] = true := by
  decide +kernel

private def c6_97 : run g6 6 cl6 4935 [(4935, 0x44079975c56ef0),
  (4945, 0x44079815c46edb),
  (4955, 0x43f796c5c46ec6),
  (4965, 0x44079565c46eb0),
  (4975, 0x44079405c46e9b)] = true := by
  decide +kernel

private def c6_98 : run g6 6 cl6 4985 [(4985, 0x43f792b5c46e86),
  (4995, 0x44079155c46e70),
  (5005, 0x43f79005c46e5b),
  (5015, 0x43f78ea5c36e46),
  (5025, 0x43f78d55c46e30)] = true := by
  decide +kernel

private def c6_99 : run g6 6 cl6 5035 [(5035, 0x43f78bf5c36e1b),
  (5045, 0x43f78aa5c36e06),
  (5055, 0x43f78945c36df1),
  (5065, 0x43e787f5c36ddb),
  (5075, 0x43f78695c36dc6)] = true := by
  decide +kernel

private def c6_100 : run g6 6 cl6 5085 [(5085, 0x43e78545c26db1),
  (5095, 0x43f783e5c26d9c),
  (5105, 0x43e78295c36d86),
  (5115, 0x43e78135c26d71),
  (5125, 0x43e77fe5c26d5c)] = true := by
  decide +kernel

private def c6_101 : run g6 6 cl6 5135 [(5135, 0x43e77e85c26d47),
  (5145, 0x43e77d35c16d32),
  (5155, 0x43e77bd5c26d1c),
  (5165, 0x43e77a85c26d07),
  (5175, 0x43e77925c16cf2)] = true := by
  decide +kernel

private def c6_102 : run g6 6 cl6 5185 [(5185, 0x43e777d5c16cdd),
  (5195, 0x43d77685c16cc8),
  (5205, 0x43e77525c06cb3),
  (5215, 0x43d773d5c16c9d),
  (5225, 0x43e77275c16c88)] = true := by
  decide +kernel

private def c6_103 : run g6 6 cl6 5235 [(5235, 0x43d77125c16c73),
  (5245, 0x43d76fd5c06c5e),
  (5255, 0x43d76e75c06c49),
  (5265, 0x43d76d25c06c34),
  (5275, 0x43c76bd5c06c1f)] = true := by
  decide +kernel

private def c6_104 : run g6 6 cl6 5285 [(5285, 0x43d76a75bf6c0a),
  (5295, 0x43d76925bf6bf5),
  (5305, 0x43c767d5bf6be0),
  (5315, 0x43d76675c06bca),
  (5325, 0x43c76525c06bb5)] = true := by
  decide +kernel

private def c6_105 : run g6 6 cl6 5335 [(5335, 0x43c763d5bf6ba0),
  (5345, 0x43c76275bf6b8b),
  (5355, 0x43c76125bf6b76),
  (5365, 0x43c75fd5bf6b61),
  (5375, 0x43c75e75bf6b4c)] = true := by
  decide +kernel

private def c6_106 : run g6 6 cl6 5385 [(5385, 0x43c75d25be6b37),
  (5395, 0x43c75bd5be6b22),
  (5405, 0x43b75a85be6b0d),
  (5415, 0x43c75925be6af8),
  (5425, 0x43c757d5be6ae3)] = true := by
  decide +kernel

private def c6_107 : run g6 6 cl6 5435 [(5435, 0x43b75685be6ace),
  (5445, 0x43b75535be6ab9),
  (5455, 0x43c753d5be6aa4),
  (5465, 0x43b75285bd6a8f),
  (5475, 0x43b75135bd6a7a)] = true := by
  decide +kernel

private def c6_108 : run g6 6 cl6 5485 [(5485, 0x43b74fe5bc6a66),
  (5495, 0x43a74e95bc6a51),
  (5505, 0x43b74d35bc6a3c),
  (5515, 0x43b74be5bc6a27),
  (5525, 0x43a74a95bc6a12)] = true := by
  decide +kernel

private def c6_109 : run g6 6 cl6 5535 [(5535, 0x43a74945bc69fd),
  (5545, 0x43a747f5bc69e8),
  (5555, 0x43b74695bc69d3),
  (5565, 0x43a74545bc69be),
  (5575, 0x43a743f5bc69a9)] = true := by
  decide +kernel

private def c6_110 : run g6 6 cl6 5585 [(5585, 0x43a742a5bb6995),
  (5595, 0x43a74155bb6980),
  (5605, 0x43974005bb696b),
  (5615, 0x43973eb5bb6956),
  (5625, 0x43973d65bb6941)] = true := by
  decide +kernel

private def c6_111 : run g6 6 cl6 5635 [(5635, 0x43a73c05bb692c),
  (5645, 0x43a73ab5ba6918),
  (5655, 0x43973965ba6903),
  (5665, 0x43973815ba68ee),
  (5675, 0x439736c5ba68d9)] = true := by
  decide +kernel

private def c6_112 : run g6 6 cl6 5685 [(5685, 0x43973575ba68c4),
  (5695, 0x43973425b968b0),
  (5705, 0x439732d5b9689b),
  (5715, 0x43873185b96886),
  (5725, 0x43873035b96871)] = true := by
  decide +kernel

private def c6_113 : run g6 6 cl6 5735 [(5735, 0x43872ee5b8685d),
  (5745, 0x43872d95b86848),
  (5755, 0x43872c45b96833),
  (5765, 0x43872af5b9681e),
  (5775, 0x438729a5b8680a)] = true := by
  decide +kernel

private def c6_114 : run g6 6 cl6 5785 [(5785, 0x43872855b867f5),
  (5795, 0x43772705b867e0),
  (5805, 0x437725b5b767cc),
  (5815, 0x43772465b767b7),
  (5825, 0x43772315b867a2)] = true := by
  decide +kernel

private def c6_115 : run g6 6 cl6 5835 [(5835, 0x437721c5b7678e),
  (5845, 0x43772075b76779),
  (5855, 0x43771f25b76764),
  (5865, 0x43771dd5b66750),
  (5875, 0x43771c85b6673b)] = true := by
  decide +kernel

private def c6_116 : run g6 6 cl6 5885 [(5885, 0x43771b35b76726),
  (5895, 0x437719e5b66712),
  (5905, 0x43771895b666fd),
  (5915, 0x43671755b666e8),
  (5925, 0x43671605b666d4)] = true := by
  decide +kernel

private def c6_117 : run g6 6 cl6 5935 [(5935, 0x436714b5b666bf),
  (5945, 0x43671365b566ab),
  (5955, 0x43671215b56696),
  (5965, 0x436710c5b56682),
  (5975, 0x43670f75b5666d)] = true := by
  decide +kernel

private def c6_118 : run g6 6 cl6 5985 [(5985, 0x43670e25b56658),
  (5995, 0x43570ce5b46644),
  (6005, 0x43570b95b5662f),
  (6015, 0x43570a45b4661b),
  (6025, 0x435708f5b46606)] = true := by
  decide +kernel

private def c6_119 : run g6 6 cl6 6035 [(6035, 0x435707a5b465f2),
  (6045, 0x43570655b465dd),
  (6055, 0x43570515b365c9),
  (6065, 0x435703c5b465b4),
  (6075, 0x43570275b365a0)] = true := by
  decide +kernel

private def c6_120 : run g6 6 cl6 6085 [(6085, 0x43570125b3658b),
  (6095, 0x4356ffd5b36577),
  (6105, 0x4346fe95b36562),
  (6115, 0x4346fd45b2654e),
  (6125, 0x4346fbf5b36539)] = true := by
  decide +kernel

private def c6_121 : run g6 6 cl6 6135 [(6135, 0x4346faa5b26525),
  (6145, 0x4346f965b26511),
  (6155, 0x4346f815b264fc),
  (6165, 0x4346f6c5b164e8),
  (6175, 0x4336f585b264d3)] = true := by
  decide +kernel

private def c6_122 : run g6 6 cl6 6185 [(6185, 0x4336f435b164bf),
  (6195, 0x4336f2e5b164ab),
  (6205, 0x4346f195b16496),
  (6215, 0x4336f055b16482),
  (6225, 0x4336ef05b1646d)] = true := by
  decide +kernel

private def c6_123 : run g6 6 cl6 6235 [(6235, 0x4336edb5b06459),
  (6245, 0x4326ec75b06445),
  (6255, 0x4336eb25b06430),
  (6265, 0x4336e9d5b0641c),
  (6275, 0x4326e895af6408)] = true := by
  decide +kernel

private def c6_124 : run g6 6 cl6 6285 [(6285, 0x4326e745b063f3),
  (6295, 0x4336e5f5af63df),
  (6305, 0x4326e4b5af63cb),
  (6315, 0x4326e365af63b6),
  (6325, 0x4326e225af63a2)] = true := by
  decide +kernel

private def c6_125 : run g6 6 cl6 6335 [(6335, 0x4326e0d5af638e),
  (6345, 0x4326df85ae637a),
  (6355, 0x4316de45af6365),
  (6365, 0x4326dcf5ae6351),
  (6375, 0x4316dbb5ae633d)] = true := by
  decide +kernel

private def c6_126 : run g6 6 cl6 6385 [(6385, 0x4316da65ad6329),
  (6395, 0x4316d925ae6314),
  (6405, 0x4316d7d5ad6300),
  (6415, 0x4316d685ad62ec),
  (6425, 0x4316d545ad62d8)] = true := by
  decide +kernel

private def c6_127 : run g6 6 cl6 6435 [(6435, 0x4316d3f5ad62c3),
  (6445, 0x4306d2b5ad62af),
  (6455, 0x4316d165ad629b),
  (6465, 0x4306d025ac6287),
  (6475, 0x4306ced5ac6273)] = true := by
  decide +kernel

private def c6_128 : run g6 6 cl6 6485 [(6485, 0x4306cd95ac625e),
  (6495, 0x4306cc45ac624a),
  (6505, 0x4306cb05ac6236),
  (6515, 0x4306c9b5ab6222),
  (6525, 0x42f6c875ab620e)] = true := by
  decide +kernel

private def c6_129 : run g6 6 cl6 6535 [(6535, 0x4306c725ab61fa),
  (6545, 0x42f6c5e5ab61e6),
  (6555, 0x42f6c4a5aa61d2),
  (6565, 0x42f6c355ab61bd),
  (6575, 0x42f6c215ab61a9)] = true := by
  decide +kernel

private def c6_130 : run g6 6 cl6 6585 [(6585, 0x42f6c0c5aa6195),
  (6595, 0x42f6bf85aa6181),
  (6605, 0x42f6be35aa616d),
  (6615, 0x42f6bcf5aa6159),
  (6625, 0x42e6bbb5a96145)] = true := by
  decide +kernel

private def c6_131 : run g6 6 cl6 6635 [(6635, 0x42e6ba65a96131),
  (6645, 0x42e6b925a9611d),
  (6655, 0x42e6b7d5a96109),
  (6665, 0x42e6b695a860f5),
  (6675, 0x42e6b555a860e1)] = true := by
  decide +kernel

private def c6_132 : run g6 6 cl6 6685 [(6685, 0x42e6b405a860cd),
  (6695, 0x42e6b2c5a860b9),
  (6705, 0x42d6b185a860a5),
  (6715, 0x42e6b035a76091),
  (6725, 0x42d6aef5a7607d)] = true := by
  decide +kernel

private def c6_133 : run g6 6 cl6 6735 [(6735, 0x42d6adb5a76069),
  (6745, 0x42d6ac65a76055),
  (6755, 0x42d6ab25a76041),
  (6765, 0x42d6a9e5a7602d),
  (6775, 0x42c6a8a5a66019)] = true := by
  decide +kernel

private def c6_134 : run g6 6 cl6 6785 [(6785, 0x42d6a755a66005),
  (6795, 0x42c6a615a65ff1),
  (6805, 0x42c6a4d5a65fdd),
  (6815, 0x42d6a385a65fc9),
  (6825, 0x42c6a245a65fb5)] = true := by
  decide +kernel

private def c6_135 : run g6 6 cl6 6835 [(6835, 0x42c6a105a65fa1),
  (6845, 0x42b69fc5a55f8e),
  (6855, 0x42b69e85a55f7a),
  (6865, 0x42c69d35a55f66),
  (6875, 0x42b69bf5a55f52)] = true := by
  decide +kernel

private def c6_136 : run g6 6 cl6 6885 [(6885, 0x42b69ab5a45f3e),
  (6895, 0x42b69975a45f2a),
  (6905, 0x42b69825a45f16),
  (6915, 0x42b696e5a35f03),
  (6925, 0x42b695a5a35eef)] = true := by
  decide +kernel

private def c6_137 : run g6 6 cl6 6935 [(6935, 0x42a69465a35edb),
  (6945, 0x42a69325a35ec7),
  (6955, 0x42a691e5a35eb3),
  (6965, 0x42b69095a35e9f),
  (6975, 0x42a68f55a25e8c)] = true := by
  decide +kernel

private def c6_138 : run g6 6 cl6 6985 [(6985, 0x42a68e15a25e78),
  (6995, 0x42a68cd5a25e64),
  (7005, 0x42a68b95a25e50),
  (7015, 0x42968a55a15e3d),
  (7025, 0x42968915a15e29)] = true := by
  decide +kernel

private def c6_139 : run g6 6 cl6 7035 [(7035, 0x429687d5a25e15),
  (7045, 0x42968695a25e01),
  (7055, 0x42968545a15dee),
  (7065, 0x42968405a15dda),
  (7075, 0x429682c5a15dc6)] = true := by
  decide +kernel

private def c6_140 : run g6 6 cl6 7085 [(7085, 0x42968185a15db2),
  (7095, 0x42968045a05d9f),
  (7105, 0x42867f05a05d8b),
  (7115, 0x42867dc5a05d77),
  (7125, 0x42867c859f5d64)] = true := by
  decide +kernel

private def c6_141 : run g6 6 cl6 7135 [(7135, 0x42867b45a05d50),
  (7145, 0x42867a05a05d3c),
  (7155, 0x428678c59f5d29),
  (7165, 0x428677859f5d15),
  (7175, 0x427676459f5d01)] = true := by
  decide +kernel

private def c6_142 : run g6 6 cl6 7185 [(7185, 0x427675059e5cee),
  (7195, 0x427673c59e5cda),
  (7205, 0x427672859e5cc7),
  (7215, 0x427671459e5cb3),
  (7225, 0x427670059e5c9f)] = true := by
  decide +kernel

private def c6_143 : run g6 6 cl6 7235 [(7235, 0x42766ec59d5c8c),
  (7245, 0x42766d859d5c78),
  (7255, 0x42766c459d5c65),
  (7265, 0x42766b059d5c51),
  (7275, 0x426669c59c5c3e)] = true := by
  decide +kernel

private def c6_144 : run g6 6 cl6 7285 [(7285, 0x426668859c5c2a),
  (7295, 0x425667559c5c17),
  (7305, 0x425666159c5c03),
  (7315, 0x425664d59c5bef),
  (7325, 0x425663959b5bdc)] = true := by
  decide +kernel

private def c6_145 : run g6 6 cl6 7335 [(7335, 0x425662559c5bc8),
  (7345, 0x425661159b5bb5),
  (7355, 0x42565fd59b5ba1),
  (7365, 0x42565e959b5b8e),
  (7375, 0x42465d659b5b7a)] = true := by
  decide +kernel

private def c6_146 : run g6 6 cl6 7385 [(7385, 0x42465c259a5b67),
  (7395, 0x42465ae59a5b54),
  (7405, 0x424659a59a5b40),
  (7415, 0x42465865995b2d),
  (7425, 0x424657259a5b19)] = true := by
  decide +kernel

private def c6_147 : run g6 6 cl6 7435 [(7435, 0x423655f5995b06),
  (7445, 0x424654b5995af2),
  (7455, 0x42465375995adf),
  (7465, 0x42465235985acc),
  (7475, 0x424650f5985ab8)] = true := by
  decide +kernel

private def c6_148 : run g6 6 cl6 7485 [(7485, 0x42364fc5985aa5),
  (7495, 0x42364e85985a91),
  (7505, 0x42364d45985a7e),
  (7515, 0x42364c05975a6b),
  (7525, 0x42264ad5985a57)] = true := by
  decide +kernel

private def c6_149 : run g6 6 cl6 7535 [(7535, 0x42264995975a44),
  (7545, 0x42364855965a31),
  (7555, 0x42364715975a1d),
  (7565, 0x422645e5965a0a),
  (7575, 0x422644a59659f7)] = true := by
  decide +kernel

private def c6_150 : run g6 6 cl6 7585 [(7585, 0x422643659659e3),
  (7595, 0x421642359659d0),
  (7605, 0x421640f59559bd),
  (7615, 0x42263fb59659a9),
  (7625, 0x42163e85955996)] = true := by
  decide +kernel

private def c6_151 : run g6 6 cl6 7635 [(7635, 0x42163d45955983),
  (7645, 0x42163c05945970),
  (7655, 0x42063ad595595c),
  (7665, 0x42163995945949),
  (7675, 0x42163855945936)] = true := by
  decide +kernel

private def c6_152 : run g6 6 cl6 7685 [(7685, 0x42063725935923),
  (7695, 0x420635e594590f),
  (7705, 0x421634a59358fc),
  (7715, 0x420633759358e9),
  (7725, 0x420632359358d6)] = true := by
  decide +kernel

private def c6_153 : run g6 6 cl6 7735 [(7735, 0x41f631059258c3),
  (7745, 0x42062fc59358af),
  (7755, 0x41f62e9592589c),
  (7765, 0x41f62d55925889),
  (7775, 0x42062c15925876)] = true := by
  decide +kernel

private def c6_154 : run g6 6 cl6 7785 [(7785, 0x41f62ae5915863),
  (7795, 0x41f629a5915850),
  (7805, 0x41e6287592583c),
  (7815, 0x41f62735915829),
  (7825, 0x41e62605915816)] = true := by
  decide +kernel

private def c6_155 : run g6 6 cl6 7835 [(7835, 0x41e624c5905803),
  (7845, 0x41e623959057f0),
  (7855, 0x41e622559057dd),
  (7865, 0x41d621258f57ca),
  (7875, 0x41e61fe58f57b7)] = true := by
  decide +kernel

private def c6_156 : run g6 6 cl6 7885 [(7885, 0x41d61eb58f57a4),
  (7895, 0x41e61d758f5791),
  (7905, 0x41d61c458f577d),
  (7915, 0x41d61b058f576a),
  (7925, 0x41d619d58f5757)] = true := by
  decide +kernel

private def c6_157 : run g6 6 cl6 7935 [(7935, 0x41d618958e5744),
  (7945, 0x41d617658e5731),
  (7955, 0x41c616358e571e),
  (7965, 0x41c614f58e570b),
  (7975, 0x41c613c58e56f8)] = true := by
  decide +kernel

private def c6_158 : run g6 6 cl6 7985 [(7985, 0x41c612858d56e5),
  (7995, 0x41c611558d56d2),
  (8005, 0x41c610158d56bf),
  (8015, 0x41c60ee58d56ac),
  (8025, 0x41b60db58c5699)] = true := by
  decide +kernel

private def c6_159 : run g6 6 cl6 8035 [(8035, 0x41c60c758c5686),
  (8045, 0x41b60b458c5673),
  (8055, 0x41b60a158b5661),
  (8065, 0x41b608d58b564e),
  (8075, 0x41b607a58b563b)] = true := by
  decide +kernel

private def c6_160 : run g6 6 cl6 8085 [(8085, 0x41a606758a5628),
  (8095, 0x41b605358a5615),
  (8105, 0x41a604058a5602),
  (8115, 0x41a602d58a55ef),
  (8125, 0x41a601958a55dc)] = true := by
  decide +kernel

private def c6_161 : run g6 6 cl6 8135 [(8135, 0x41a600658a55c9),
  (8145, 0x4195ff358a55b6),
  (8155, 0x41a5fdf58955a4),
  (8165, 0x41a5fcc5895591),
  (8175, 0x4195fb9588557e)] = true := by
  decide +kernel

private def c6_162 : run g6 6 cl6 8185 [(8185, 0x4195fa6588556b),
  (8195, 0x4195f925885558),
  (8205, 0x4195f7f5885545),
  (8215, 0x4195f6c5875533),
  (8225, 0x4185f595875520)] = true := by
  decide +kernel

private def c6_163 : run g6 6 cl6 8235 [(8235, 0x4195f45587550d),
  (8245, 0x4185f3258754fa),
  (8255, 0x4185f1f58754e7),
  (8265, 0x4185f0c58654d5),
  (8275, 0x4175ef958654c2)] = true := by
  decide +kernel

private def c6_164 : run g6 6 cl6 8285 [(8285, 0x4185ee558654af),
  (8295, 0x4185ed2586549c),
  (8305, 0x4175ebf585548a),
  (8315, 0x4175eac5855477),
  (8325, 0x4175e995855464)] = true := by
  decide +kernel

private def c6_165 : run g6 6 cl6 8335 [(8335, 0x4165e865855451),
  (8345, 0x4165e73584543f),
  (8355, 0x4175e5f584542c),
  (8365, 0x4175e4c5845419),
  (8375, 0x4165e395835407)] = true := by
  decide +kernel

private def c6_166 : run g6 6 cl6 8385 [(8385, 0x4165e2658353f4),
  (8395, 0x4165e1358453e1),
  (8405, 0x4155e0058353cf),
  (8415, 0x4155ded58353bc),
  (8425, 0x4155dda58353a9)] = true := by
  decide +kernel

private def c6_167 : run g6 6 cl6 8435 [(8435, 0x4155dc75825397),
  (8445, 0x4155db45825384),
  (8455, 0x4155da05825371),
  (8465, 0x4155d8d581535f),
  (8475, 0x4155d7a582534c)] = true := by
  decide +kernel

private def c6_168 : run g6 6 cl6 8485 [(8485, 0x4155d67581533a),
  (8495, 0x4145d545815327),
  (8505, 0x4145d415815314),
  (8515, 0x4145d2e5805302),
  (8525, 0x4145d1b58052ef)] = true := by
  decide +kernel

private def c6_169 : run g6 6 cl6 8535 [(8535, 0x4145d0858052dd),
  (8545, 0x4145cf558052ca),
  (8555, 0x4145ce257f52b8),
  (8565, 0x4135ccf57f52a5),
  (8575, 0x4135cbc57e5293)] = true := by
  decide +kernel

private def c6_170 : run g6 6 cl6 8585 [(8585, 0x4135ca957f5280),
  (8595, 0x4135c9657e526e),
  (8605, 0x4135c8357e525b),
  (8615, 0x4135c7057d5249),
  (8625, 0x4125c5e57e5236)] = true := by
  decide +kernel

private def c6_171 : run g6 6 cl6 8635 [(8635, 0x4125c4b57d5224),
  (8645, 0x4125c3857d5211),
  (8655, 0x4115c2557d51ff),
  (8665, 0x4115c1257d51ec),
  (8675, 0x4115bff57c51da)] = true := by
  decide +kernel

private def c6_172 : run g6 6 cl6 8685 [(8685, 0x4115bec57c51c7),
  (8695, 0x4115bd957c51b5),
  (8705, 0x4115bc657b51a3),
  (8715, 0x4115bb357b5190),
  (8725, 0x4105ba157b517e)] = true := by
  decide +kernel

private def c6_173 : run g6 6 cl6 8735 [(8735, 0x4105b8e57b516b),
  (8745, 0x4105b7b57a5159),
  (8755, 0x4105b6857a5147),
  (8765, 0x4105b5557a5134),
  (8775, 0x4105b4257a5122)] = true := by
  decide +kernel

private def c6_174 : run g6 6 cl6 8785 [(8785, 0x40f5b305795110),
  (8795, 0x40f5b1d57950fd),
  (8805, 0x40f5b0a57950eb),
  (8815, 0x40f5af757950d8),
  (8825, 0x40f5ae457950c6)] = true := by
  decide +kernel

private def c6_175 : run g6 6 cl6 8835 [(8835, 0x40e5ad257850b4),
  (8845, 0x40e5abf57750a2),
  (8855, 0x40e5aac578508f),
  (8865, 0x40f5a99577507d),
  (8875, 0x40e5a87577506b)] = true := by
  decide +kernel

private def c6_176 : run g6 6 cl6 8885 [(8885, 0x40e5a745775058),
  (8895, 0x40e5a615775046),
  (8905, 0x40e5a4e5765034),
  (8915, 0x40d5a3c5765022),
  (8925, 0x40d5a29576500f)] = true := by
  decide +kernel

private def c6_177 : run g6 6 cl6 8935 [(8935, 0x40d5a165764ffd),
  (8945, 0x40c5a045754feb),
  (8955, 0x40d59f15754fd9),
  (8965, 0x40d59de5744fc7),
  (8975, 0x40c59cc5754fb4)] = true := by
  decide +kernel

private def c6_178 : run g6 6 cl6 8985 [(8985, 0x40c59b95744fa2),
  (8995, 0x40c59a65744f90),
  (9005, 0x40b59945734f7e),
  (9015, 0x40c59815734f6c),
  (9025, 0x40c596e5744f59)] = true := by
  decide +kernel

private def c6_179 : run g6 6 cl6 9035 [(9035, 0x40b595c5734f47),
  (9045, 0x40b59495734f35),
  (9055, 0x40b59365724f23),
  (9065, 0x40b59245724f11),
  (9075, 0x40b59115724eff)] = true := by
  decide +kernel

private def c6_180 : run g6 6 cl6 9085 [(9085, 0x40a58ff5714eed),
  (9095, 0x40a58ec5714edb),
  (9105, 0x40b58d95714ec8),
  (9115, 0x40a58c75714eb6),
  (9125, 0x40a58b45714ea4)] = true := by
  decide +kernel

private def c6_181 : run g6 6 cl6 9135 [(9135, 0x40958a25704e92),
  (9145, 0x40a588f5704e80),
  (9155, 0x409587d5704e6e),
  (9165, 0x409586a56f4e5c),
  (9175, 0x409585856f4e4a),
  (9185, 0x409584556f4e38)] = true := by
  decide +kernel

private def c6_182 : run g6 6 cl6 9195 [(9195, 0x408583356f4e26),
  (9205, 0x408582056e4e14),
  (9215, 0x408580e56e4e02),
  (9225, 0x40857fb56e4df0),
  (9235, 0x40757e956d4dde),
  (9245, 0x40857d656d4dcc)] = true := by
  decide +kernel

private def c6_183 : run g6 6 cl6 9255 [(9255, 0x40757c456d4dba),
  (9265, 0x40857b156d4da8),
  (9275, 0x407579f56c4d96),
  (9285, 0x407578c56c4d84),
  (9295, 0x407577a56c4d72),
  (9305, 0x406576856c4d60)] = true := by
  decide +kernel

private def c6_184 : run g6 6 cl6 9315 [(9315, 0x407575556c4d4e),
  (9325, 0x406574356b4d3c),
  (9335, 0x406573056b4d2a),
  (9345, 0x406571e56a4d19),
  (9355, 0x405570c56a4d07),
  (9365, 0x40656f956a4cf5)] = true := by
  decide +kernel

private def c6_185 : run g6 6 cl6 9375 [(9375, 0x40556e756a4ce3),
  (9385, 0x40656d45694cd1),
  (9395, 0x40556c25694cbf),
  (9405, 0x40456b05694cad),
  (9415, 0x405569d5684c9c),
  (9425, 0x404568b5684c8a)] = true := by
  decide +kernel

private def c6_186 : run g6 6 cl6 9435 [(9435, 0x40456795684c78),
  (9445, 0x40456665684c66),
  (9455, 0x40456545684c54),
  (9465, 0x40356425684c42),
  (9475, 0x404562f5664c31),
  (9485, 0x404561d5664c1f)] = true := by
  decide +kernel

private def c6_187 : run g6 6 cl6 9495 [(9495, 0x403560b5664c0d),
  (9505, 0x40355f95664bfb),
  (9515, 0x40355e65654bea),
  (9525, 0x40355d45654bd8),
  (9535, 0x40255c25654bc6),
  (9545, 0x40255b05654bb4)] = true := by
  decide +kernel

private def c6_188 : run g6 6 cl6 9555 [(9555, 0x402559d5644ba3),
  (9565, 0x402558b5644b91),
  (9575, 0x40255795644b7f),
  (9585, 0x40155675644b6d),
  (9595, 0x40255545634b5c),
  (9605, 0x40155425634b4a)] = true := by
  decide +kernel

private def c6_189 : run g6 6 cl6 9615 [(9615, 0x40155305634b38),
  (9625, 0x401551e5624b27),
  (9635, 0x400550c5624b15),
  (9645, 0x40054fa5624b03),
  (9655, 0x40154e75614af2),
  (9665, 0x40054d55614ae0)] = true := by
  decide +kernel

private def c6_190 : run g6 6 cl6 9675 [(9675, 0x40054c35624ace),
  (9685, 0x40054b15614abd),
  (9695, 0x3ff549f5614aab),
  (9705, 0x3ff548d5604a9a),
  (9715, 0x3ff547b5604a88),
  (9725, 0x3ff54685604a76)] = true := by
  decide +kernel

private def c6_191 : run g6 6 cl6 9735 [(9735, 0x3ff545655f4a65),
  (9745, 0x3ff544455f4a53),
  (9755, 0x3ff543255f4a42),
  (9765, 0x3fe542055f4a30),
  (9775, 0x3fe540e55e4a1f),
  (9785, 0x3fe53fc55e4a0d)] = true := by
  decide +kernel

private def c6_192 : run g6 6 cl6 9795 [(9795, 0x3fe53ea55d49fc),
  (9805, 0x3fd53d855d49ea),
  (9815, 0x3fd53c655d49d9),
  (9825, 0x3fd53b455d49c7),
  (9835, 0x3fd53a255c49b6),
  (9845, 0x3fc539055c49a4)] = true := by
  decide +kernel

private def c6_193 : run g6 6 cl6 9855 [(9855, 0x3fc537e55b4993),
  (9865, 0x3fc536c55c4981),
  (9875, 0x3fc535a55b4970),
  (9885, 0x3fc534855b495e),
  (9895, 0x3fc533655a494d),
  (9905, 0x3fb532455b493b)] = true := by
  decide +kernel

private def c6_194 : run g6 6 cl6 9915 [(9915, 0x3fb531255a492a),
  (9925, 0x3fb530055a4918),
  (9935, 0x3fb52ee5594907),
  (9945, 0x3fb52dc55948f6),
  (9955, 0x3fb52ca55948e4),
  (9965, 0x3fb52b855848d3)] = true := by
  decide +kernel

private def c6_195 : run g6 6 cl6 9975 [(9975, 0x3fa52a655948c1),
  (9985, 0x3fa529455848b0),
  (9995, 0x3fa5282557489f)] = true := by
  decide +kernel

private theorem q6_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 685) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 385 with hx0_12 | hx0_12
  · rcases Nat.lt_or_ge d 235 with hx0_6 | hx0_6
    · rcases Nat.lt_or_ge d 135 with hx0_3 | hx0_3
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
        exact run_sound _ 5 k c6_0 hk
      · rcases Nat.lt_or_ge d 185 with hx1_3 | hx1_3
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 135 + 10 * k := ⟨(d - 135) / 10, by omega, by omega⟩
          exact run_sound _ 135 k c6_1 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 185 + 10 * k := ⟨(d - 185) / 10, by omega, by omega⟩
          exact run_sound _ 185 k c6_2 hk
    · rcases Nat.lt_or_ge d 285 with hx3_6 | hx3_6
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 235 + 10 * k := ⟨(d - 235) / 10, by omega, by omega⟩
        exact run_sound _ 235 k c6_3 hk
      · rcases Nat.lt_or_ge d 335 with hx4_6 | hx4_6
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 285 + 10 * k := ⟨(d - 285) / 10, by omega, by omega⟩
          exact run_sound _ 285 k c6_4 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 335 + 10 * k := ⟨(d - 335) / 10, by omega, by omega⟩
          exact run_sound _ 335 k c6_5 hk
  · rcases Nat.lt_or_ge d 535 with hx6_12 | hx6_12
    · rcases Nat.lt_or_ge d 435 with hx6_9 | hx6_9
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 385 + 10 * k := ⟨(d - 385) / 10, by omega, by omega⟩
        exact run_sound _ 385 k c6_6 hk
      · rcases Nat.lt_or_ge d 485 with hx7_9 | hx7_9
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 435 + 10 * k := ⟨(d - 435) / 10, by omega, by omega⟩
          exact run_sound _ 435 k c6_7 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 485 + 10 * k := ⟨(d - 485) / 10, by omega, by omega⟩
          exact run_sound _ 485 k c6_8 hk
    · rcases Nat.lt_or_ge d 585 with hx9_12 | hx9_12
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 535 + 10 * k := ⟨(d - 535) / 10, by omega, by omega⟩
        exact run_sound _ 535 k c6_9 hk
      · rcases Nat.lt_or_ge d 635 with hx10_12 | hx10_12
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 585 + 10 * k := ⟨(d - 585) / 10, by omega, by omega⟩
          exact run_sound _ 585 k c6_10 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 635 + 10 * k := ⟨(d - 635) / 10, by omega, by omega⟩
          exact run_sound _ 635 k c6_11 hk

private theorem q6_1 {d : ℕ} (hd10 : d % 10 = 5) (hl : 685 ≤ d) (hd : d < 1285) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 985 with hx12_24 | hx12_24
  · rcases Nat.lt_or_ge d 835 with hx12_18 | hx12_18
    · rcases Nat.lt_or_ge d 735 with hx12_15 | hx12_15
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 685 + 10 * k := ⟨(d - 685) / 10, by omega, by omega⟩
        exact run_sound _ 685 k c6_12 hk
      · rcases Nat.lt_or_ge d 785 with hx13_15 | hx13_15
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 735 + 10 * k := ⟨(d - 735) / 10, by omega, by omega⟩
          exact run_sound _ 735 k c6_13 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 785 + 10 * k := ⟨(d - 785) / 10, by omega, by omega⟩
          exact run_sound _ 785 k c6_14 hk
    · rcases Nat.lt_or_ge d 885 with hx15_18 | hx15_18
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 835 + 10 * k := ⟨(d - 835) / 10, by omega, by omega⟩
        exact run_sound _ 835 k c6_15 hk
      · rcases Nat.lt_or_ge d 935 with hx16_18 | hx16_18
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 885 + 10 * k := ⟨(d - 885) / 10, by omega, by omega⟩
          exact run_sound _ 885 k c6_16 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 935 + 10 * k := ⟨(d - 935) / 10, by omega, by omega⟩
          exact run_sound _ 935 k c6_17 hk
  · rcases Nat.lt_or_ge d 1135 with hx18_24 | hx18_24
    · rcases Nat.lt_or_ge d 1035 with hx18_21 | hx18_21
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 985 + 10 * k := ⟨(d - 985) / 10, by omega, by omega⟩
        exact run_sound _ 985 k c6_18 hk
      · rcases Nat.lt_or_ge d 1085 with hx19_21 | hx19_21
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1035 + 10 * k := ⟨(d - 1035) / 10, by omega, by omega⟩
          exact run_sound _ 1035 k c6_19 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1085 + 10 * k := ⟨(d - 1085) / 10, by omega, by omega⟩
          exact run_sound _ 1085 k c6_20 hk
    · rcases Nat.lt_or_ge d 1185 with hx21_24 | hx21_24
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1135 + 10 * k := ⟨(d - 1135) / 10, by omega, by omega⟩
        exact run_sound _ 1135 k c6_21 hk
      · rcases Nat.lt_or_ge d 1235 with hx22_24 | hx22_24
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1185 + 10 * k := ⟨(d - 1185) / 10, by omega, by omega⟩
          exact run_sound _ 1185 k c6_22 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1235 + 10 * k := ⟨(d - 1235) / 10, by omega, by omega⟩
          exact run_sound _ 1235 k c6_23 hk

private theorem q6_2 {d : ℕ} (hd10 : d % 10 = 5) (hl : 1285 ≤ d) (hd : d < 1885) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 1585 with hx24_36 | hx24_36
  · rcases Nat.lt_or_ge d 1435 with hx24_30 | hx24_30
    · rcases Nat.lt_or_ge d 1335 with hx24_27 | hx24_27
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1285 + 10 * k := ⟨(d - 1285) / 10, by omega, by omega⟩
        exact run_sound _ 1285 k c6_24 hk
      · rcases Nat.lt_or_ge d 1385 with hx25_27 | hx25_27
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1335 + 10 * k := ⟨(d - 1335) / 10, by omega, by omega⟩
          exact run_sound _ 1335 k c6_25 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1385 + 10 * k := ⟨(d - 1385) / 10, by omega, by omega⟩
          exact run_sound _ 1385 k c6_26 hk
    · rcases Nat.lt_or_ge d 1485 with hx27_30 | hx27_30
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1435 + 10 * k := ⟨(d - 1435) / 10, by omega, by omega⟩
        exact run_sound _ 1435 k c6_27 hk
      · rcases Nat.lt_or_ge d 1535 with hx28_30 | hx28_30
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1485 + 10 * k := ⟨(d - 1485) / 10, by omega, by omega⟩
          exact run_sound _ 1485 k c6_28 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1535 + 10 * k := ⟨(d - 1535) / 10, by omega, by omega⟩
          exact run_sound _ 1535 k c6_29 hk
  · rcases Nat.lt_or_ge d 1735 with hx30_36 | hx30_36
    · rcases Nat.lt_or_ge d 1635 with hx30_33 | hx30_33
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1585 + 10 * k := ⟨(d - 1585) / 10, by omega, by omega⟩
        exact run_sound _ 1585 k c6_30 hk
      · rcases Nat.lt_or_ge d 1685 with hx31_33 | hx31_33
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1635 + 10 * k := ⟨(d - 1635) / 10, by omega, by omega⟩
          exact run_sound _ 1635 k c6_31 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1685 + 10 * k := ⟨(d - 1685) / 10, by omega, by omega⟩
          exact run_sound _ 1685 k c6_32 hk
    · rcases Nat.lt_or_ge d 1785 with hx33_36 | hx33_36
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1735 + 10 * k := ⟨(d - 1735) / 10, by omega, by omega⟩
        exact run_sound _ 1735 k c6_33 hk
      · rcases Nat.lt_or_ge d 1835 with hx34_36 | hx34_36
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1785 + 10 * k := ⟨(d - 1785) / 10, by omega, by omega⟩
          exact run_sound _ 1785 k c6_34 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1835 + 10 * k := ⟨(d - 1835) / 10, by omega, by omega⟩
          exact run_sound _ 1835 k c6_35 hk

private theorem q6_3 {d : ℕ} (hd10 : d % 10 = 5) (hl : 1885 ≤ d) (hd : d < 2485) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 2185 with hx36_48 | hx36_48
  · rcases Nat.lt_or_ge d 2035 with hx36_42 | hx36_42
    · rcases Nat.lt_or_ge d 1935 with hx36_39 | hx36_39
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1885 + 10 * k := ⟨(d - 1885) / 10, by omega, by omega⟩
        exact run_sound _ 1885 k c6_36 hk
      · rcases Nat.lt_or_ge d 1985 with hx37_39 | hx37_39
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1935 + 10 * k := ⟨(d - 1935) / 10, by omega, by omega⟩
          exact run_sound _ 1935 k c6_37 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1985 + 10 * k := ⟨(d - 1985) / 10, by omega, by omega⟩
          exact run_sound _ 1985 k c6_38 hk
    · rcases Nat.lt_or_ge d 2085 with hx39_42 | hx39_42
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2035 + 10 * k := ⟨(d - 2035) / 10, by omega, by omega⟩
        exact run_sound _ 2035 k c6_39 hk
      · rcases Nat.lt_or_ge d 2135 with hx40_42 | hx40_42
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2085 + 10 * k := ⟨(d - 2085) / 10, by omega, by omega⟩
          exact run_sound _ 2085 k c6_40 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2135 + 10 * k := ⟨(d - 2135) / 10, by omega, by omega⟩
          exact run_sound _ 2135 k c6_41 hk
  · rcases Nat.lt_or_ge d 2335 with hx42_48 | hx42_48
    · rcases Nat.lt_or_ge d 2235 with hx42_45 | hx42_45
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2185 + 10 * k := ⟨(d - 2185) / 10, by omega, by omega⟩
        exact run_sound _ 2185 k c6_42 hk
      · rcases Nat.lt_or_ge d 2285 with hx43_45 | hx43_45
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2235 + 10 * k := ⟨(d - 2235) / 10, by omega, by omega⟩
          exact run_sound _ 2235 k c6_43 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2285 + 10 * k := ⟨(d - 2285) / 10, by omega, by omega⟩
          exact run_sound _ 2285 k c6_44 hk
    · rcases Nat.lt_or_ge d 2385 with hx45_48 | hx45_48
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2335 + 10 * k := ⟨(d - 2335) / 10, by omega, by omega⟩
        exact run_sound _ 2335 k c6_45 hk
      · rcases Nat.lt_or_ge d 2435 with hx46_48 | hx46_48
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2385 + 10 * k := ⟨(d - 2385) / 10, by omega, by omega⟩
          exact run_sound _ 2385 k c6_46 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2435 + 10 * k := ⟨(d - 2435) / 10, by omega, by omega⟩
          exact run_sound _ 2435 k c6_47 hk

private theorem q6_4 {d : ℕ} (hd10 : d % 10 = 5) (hl : 2485 ≤ d) (hd : d < 3085) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 2785 with hx48_60 | hx48_60
  · rcases Nat.lt_or_ge d 2635 with hx48_54 | hx48_54
    · rcases Nat.lt_or_ge d 2535 with hx48_51 | hx48_51
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2485 + 10 * k := ⟨(d - 2485) / 10, by omega, by omega⟩
        exact run_sound _ 2485 k c6_48 hk
      · rcases Nat.lt_or_ge d 2585 with hx49_51 | hx49_51
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2535 + 10 * k := ⟨(d - 2535) / 10, by omega, by omega⟩
          exact run_sound _ 2535 k c6_49 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2585 + 10 * k := ⟨(d - 2585) / 10, by omega, by omega⟩
          exact run_sound _ 2585 k c6_50 hk
    · rcases Nat.lt_or_ge d 2685 with hx51_54 | hx51_54
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2635 + 10 * k := ⟨(d - 2635) / 10, by omega, by omega⟩
        exact run_sound _ 2635 k c6_51 hk
      · rcases Nat.lt_or_ge d 2735 with hx52_54 | hx52_54
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2685 + 10 * k := ⟨(d - 2685) / 10, by omega, by omega⟩
          exact run_sound _ 2685 k c6_52 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2735 + 10 * k := ⟨(d - 2735) / 10, by omega, by omega⟩
          exact run_sound _ 2735 k c6_53 hk
  · rcases Nat.lt_or_ge d 2935 with hx54_60 | hx54_60
    · rcases Nat.lt_or_ge d 2835 with hx54_57 | hx54_57
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2785 + 10 * k := ⟨(d - 2785) / 10, by omega, by omega⟩
        exact run_sound _ 2785 k c6_54 hk
      · rcases Nat.lt_or_ge d 2885 with hx55_57 | hx55_57
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2835 + 10 * k := ⟨(d - 2835) / 10, by omega, by omega⟩
          exact run_sound _ 2835 k c6_55 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2885 + 10 * k := ⟨(d - 2885) / 10, by omega, by omega⟩
          exact run_sound _ 2885 k c6_56 hk
    · rcases Nat.lt_or_ge d 2985 with hx57_60 | hx57_60
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2935 + 10 * k := ⟨(d - 2935) / 10, by omega, by omega⟩
        exact run_sound _ 2935 k c6_57 hk
      · rcases Nat.lt_or_ge d 3035 with hx58_60 | hx58_60
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2985 + 10 * k := ⟨(d - 2985) / 10, by omega, by omega⟩
          exact run_sound _ 2985 k c6_58 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3035 + 10 * k := ⟨(d - 3035) / 10, by omega, by omega⟩
          exact run_sound _ 3035 k c6_59 hk

private theorem q6_5 {d : ℕ} (hd10 : d % 10 = 5) (hl : 3085 ≤ d) (hd : d < 3685) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 3385 with hx60_72 | hx60_72
  · rcases Nat.lt_or_ge d 3235 with hx60_66 | hx60_66
    · rcases Nat.lt_or_ge d 3135 with hx60_63 | hx60_63
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3085 + 10 * k := ⟨(d - 3085) / 10, by omega, by omega⟩
        exact run_sound _ 3085 k c6_60 hk
      · rcases Nat.lt_or_ge d 3185 with hx61_63 | hx61_63
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3135 + 10 * k := ⟨(d - 3135) / 10, by omega, by omega⟩
          exact run_sound _ 3135 k c6_61 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3185 + 10 * k := ⟨(d - 3185) / 10, by omega, by omega⟩
          exact run_sound _ 3185 k c6_62 hk
    · rcases Nat.lt_or_ge d 3285 with hx63_66 | hx63_66
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3235 + 10 * k := ⟨(d - 3235) / 10, by omega, by omega⟩
        exact run_sound _ 3235 k c6_63 hk
      · rcases Nat.lt_or_ge d 3335 with hx64_66 | hx64_66
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3285 + 10 * k := ⟨(d - 3285) / 10, by omega, by omega⟩
          exact run_sound _ 3285 k c6_64 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3335 + 10 * k := ⟨(d - 3335) / 10, by omega, by omega⟩
          exact run_sound _ 3335 k c6_65 hk
  · rcases Nat.lt_or_ge d 3535 with hx66_72 | hx66_72
    · rcases Nat.lt_or_ge d 3435 with hx66_69 | hx66_69
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3385 + 10 * k := ⟨(d - 3385) / 10, by omega, by omega⟩
        exact run_sound _ 3385 k c6_66 hk
      · rcases Nat.lt_or_ge d 3485 with hx67_69 | hx67_69
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3435 + 10 * k := ⟨(d - 3435) / 10, by omega, by omega⟩
          exact run_sound _ 3435 k c6_67 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3485 + 10 * k := ⟨(d - 3485) / 10, by omega, by omega⟩
          exact run_sound _ 3485 k c6_68 hk
    · rcases Nat.lt_or_ge d 3585 with hx69_72 | hx69_72
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3535 + 10 * k := ⟨(d - 3535) / 10, by omega, by omega⟩
        exact run_sound _ 3535 k c6_69 hk
      · rcases Nat.lt_or_ge d 3635 with hx70_72 | hx70_72
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3585 + 10 * k := ⟨(d - 3585) / 10, by omega, by omega⟩
          exact run_sound _ 3585 k c6_70 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3635 + 10 * k := ⟨(d - 3635) / 10, by omega, by omega⟩
          exact run_sound _ 3635 k c6_71 hk

private theorem q6_6 {d : ℕ} (hd10 : d % 10 = 5) (hl : 3685 ≤ d) (hd : d < 4285) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 3985 with hx72_84 | hx72_84
  · rcases Nat.lt_or_ge d 3835 with hx72_78 | hx72_78
    · rcases Nat.lt_or_ge d 3735 with hx72_75 | hx72_75
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3685 + 10 * k := ⟨(d - 3685) / 10, by omega, by omega⟩
        exact run_sound _ 3685 k c6_72 hk
      · rcases Nat.lt_or_ge d 3785 with hx73_75 | hx73_75
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3735 + 10 * k := ⟨(d - 3735) / 10, by omega, by omega⟩
          exact run_sound _ 3735 k c6_73 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3785 + 10 * k := ⟨(d - 3785) / 10, by omega, by omega⟩
          exact run_sound _ 3785 k c6_74 hk
    · rcases Nat.lt_or_ge d 3885 with hx75_78 | hx75_78
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3835 + 10 * k := ⟨(d - 3835) / 10, by omega, by omega⟩
        exact run_sound _ 3835 k c6_75 hk
      · rcases Nat.lt_or_ge d 3935 with hx76_78 | hx76_78
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3885 + 10 * k := ⟨(d - 3885) / 10, by omega, by omega⟩
          exact run_sound _ 3885 k c6_76 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3935 + 10 * k := ⟨(d - 3935) / 10, by omega, by omega⟩
          exact run_sound _ 3935 k c6_77 hk
  · rcases Nat.lt_or_ge d 4135 with hx78_84 | hx78_84
    · rcases Nat.lt_or_ge d 4035 with hx78_81 | hx78_81
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3985 + 10 * k := ⟨(d - 3985) / 10, by omega, by omega⟩
        exact run_sound _ 3985 k c6_78 hk
      · rcases Nat.lt_or_ge d 4085 with hx79_81 | hx79_81
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4035 + 10 * k := ⟨(d - 4035) / 10, by omega, by omega⟩
          exact run_sound _ 4035 k c6_79 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4085 + 10 * k := ⟨(d - 4085) / 10, by omega, by omega⟩
          exact run_sound _ 4085 k c6_80 hk
    · rcases Nat.lt_or_ge d 4185 with hx81_84 | hx81_84
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4135 + 10 * k := ⟨(d - 4135) / 10, by omega, by omega⟩
        exact run_sound _ 4135 k c6_81 hk
      · rcases Nat.lt_or_ge d 4235 with hx82_84 | hx82_84
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4185 + 10 * k := ⟨(d - 4185) / 10, by omega, by omega⟩
          exact run_sound _ 4185 k c6_82 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4235 + 10 * k := ⟨(d - 4235) / 10, by omega, by omega⟩
          exact run_sound _ 4235 k c6_83 hk

private theorem q6_7 {d : ℕ} (hd10 : d % 10 = 5) (hl : 4285 ≤ d) (hd : d < 4885) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 4585 with hx84_96 | hx84_96
  · rcases Nat.lt_or_ge d 4435 with hx84_90 | hx84_90
    · rcases Nat.lt_or_ge d 4335 with hx84_87 | hx84_87
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4285 + 10 * k := ⟨(d - 4285) / 10, by omega, by omega⟩
        exact run_sound _ 4285 k c6_84 hk
      · rcases Nat.lt_or_ge d 4385 with hx85_87 | hx85_87
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4335 + 10 * k := ⟨(d - 4335) / 10, by omega, by omega⟩
          exact run_sound _ 4335 k c6_85 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4385 + 10 * k := ⟨(d - 4385) / 10, by omega, by omega⟩
          exact run_sound _ 4385 k c6_86 hk
    · rcases Nat.lt_or_ge d 4485 with hx87_90 | hx87_90
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4435 + 10 * k := ⟨(d - 4435) / 10, by omega, by omega⟩
        exact run_sound _ 4435 k c6_87 hk
      · rcases Nat.lt_or_ge d 4535 with hx88_90 | hx88_90
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4485 + 10 * k := ⟨(d - 4485) / 10, by omega, by omega⟩
          exact run_sound _ 4485 k c6_88 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4535 + 10 * k := ⟨(d - 4535) / 10, by omega, by omega⟩
          exact run_sound _ 4535 k c6_89 hk
  · rcases Nat.lt_or_ge d 4735 with hx90_96 | hx90_96
    · rcases Nat.lt_or_ge d 4635 with hx90_93 | hx90_93
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4585 + 10 * k := ⟨(d - 4585) / 10, by omega, by omega⟩
        exact run_sound _ 4585 k c6_90 hk
      · rcases Nat.lt_or_ge d 4685 with hx91_93 | hx91_93
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4635 + 10 * k := ⟨(d - 4635) / 10, by omega, by omega⟩
          exact run_sound _ 4635 k c6_91 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4685 + 10 * k := ⟨(d - 4685) / 10, by omega, by omega⟩
          exact run_sound _ 4685 k c6_92 hk
    · rcases Nat.lt_or_ge d 4785 with hx93_96 | hx93_96
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4735 + 10 * k := ⟨(d - 4735) / 10, by omega, by omega⟩
        exact run_sound _ 4735 k c6_93 hk
      · rcases Nat.lt_or_ge d 4835 with hx94_96 | hx94_96
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4785 + 10 * k := ⟨(d - 4785) / 10, by omega, by omega⟩
          exact run_sound _ 4785 k c6_94 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4835 + 10 * k := ⟨(d - 4835) / 10, by omega, by omega⟩
          exact run_sound _ 4835 k c6_95 hk

private theorem q6_8 {d : ℕ} (hd10 : d % 10 = 5) (hl : 4885 ≤ d) (hd : d < 5485) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 5185 with hx96_108 | hx96_108
  · rcases Nat.lt_or_ge d 5035 with hx96_102 | hx96_102
    · rcases Nat.lt_or_ge d 4935 with hx96_99 | hx96_99
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4885 + 10 * k := ⟨(d - 4885) / 10, by omega, by omega⟩
        exact run_sound _ 4885 k c6_96 hk
      · rcases Nat.lt_or_ge d 4985 with hx97_99 | hx97_99
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4935 + 10 * k := ⟨(d - 4935) / 10, by omega, by omega⟩
          exact run_sound _ 4935 k c6_97 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 4985 + 10 * k := ⟨(d - 4985) / 10, by omega, by omega⟩
          exact run_sound _ 4985 k c6_98 hk
    · rcases Nat.lt_or_ge d 5085 with hx99_102 | hx99_102
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5035 + 10 * k := ⟨(d - 5035) / 10, by omega, by omega⟩
        exact run_sound _ 5035 k c6_99 hk
      · rcases Nat.lt_or_ge d 5135 with hx100_102 | hx100_102
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5085 + 10 * k := ⟨(d - 5085) / 10, by omega, by omega⟩
          exact run_sound _ 5085 k c6_100 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5135 + 10 * k := ⟨(d - 5135) / 10, by omega, by omega⟩
          exact run_sound _ 5135 k c6_101 hk
  · rcases Nat.lt_or_ge d 5335 with hx102_108 | hx102_108
    · rcases Nat.lt_or_ge d 5235 with hx102_105 | hx102_105
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5185 + 10 * k := ⟨(d - 5185) / 10, by omega, by omega⟩
        exact run_sound _ 5185 k c6_102 hk
      · rcases Nat.lt_or_ge d 5285 with hx103_105 | hx103_105
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5235 + 10 * k := ⟨(d - 5235) / 10, by omega, by omega⟩
          exact run_sound _ 5235 k c6_103 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5285 + 10 * k := ⟨(d - 5285) / 10, by omega, by omega⟩
          exact run_sound _ 5285 k c6_104 hk
    · rcases Nat.lt_or_ge d 5385 with hx105_108 | hx105_108
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5335 + 10 * k := ⟨(d - 5335) / 10, by omega, by omega⟩
        exact run_sound _ 5335 k c6_105 hk
      · rcases Nat.lt_or_ge d 5435 with hx106_108 | hx106_108
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5385 + 10 * k := ⟨(d - 5385) / 10, by omega, by omega⟩
          exact run_sound _ 5385 k c6_106 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5435 + 10 * k := ⟨(d - 5435) / 10, by omega, by omega⟩
          exact run_sound _ 5435 k c6_107 hk

private theorem q6_9 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5485 ≤ d) (hd : d < 6085) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 5785 with hx108_120 | hx108_120
  · rcases Nat.lt_or_ge d 5635 with hx108_114 | hx108_114
    · rcases Nat.lt_or_ge d 5535 with hx108_111 | hx108_111
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5485 + 10 * k := ⟨(d - 5485) / 10, by omega, by omega⟩
        exact run_sound _ 5485 k c6_108 hk
      · rcases Nat.lt_or_ge d 5585 with hx109_111 | hx109_111
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5535 + 10 * k := ⟨(d - 5535) / 10, by omega, by omega⟩
          exact run_sound _ 5535 k c6_109 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5585 + 10 * k := ⟨(d - 5585) / 10, by omega, by omega⟩
          exact run_sound _ 5585 k c6_110 hk
    · rcases Nat.lt_or_ge d 5685 with hx111_114 | hx111_114
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5635 + 10 * k := ⟨(d - 5635) / 10, by omega, by omega⟩
        exact run_sound _ 5635 k c6_111 hk
      · rcases Nat.lt_or_ge d 5735 with hx112_114 | hx112_114
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5685 + 10 * k := ⟨(d - 5685) / 10, by omega, by omega⟩
          exact run_sound _ 5685 k c6_112 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5735 + 10 * k := ⟨(d - 5735) / 10, by omega, by omega⟩
          exact run_sound _ 5735 k c6_113 hk
  · rcases Nat.lt_or_ge d 5935 with hx114_120 | hx114_120
    · rcases Nat.lt_or_ge d 5835 with hx114_117 | hx114_117
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5785 + 10 * k := ⟨(d - 5785) / 10, by omega, by omega⟩
        exact run_sound _ 5785 k c6_114 hk
      · rcases Nat.lt_or_ge d 5885 with hx115_117 | hx115_117
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5835 + 10 * k := ⟨(d - 5835) / 10, by omega, by omega⟩
          exact run_sound _ 5835 k c6_115 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5885 + 10 * k := ⟨(d - 5885) / 10, by omega, by omega⟩
          exact run_sound _ 5885 k c6_116 hk
    · rcases Nat.lt_or_ge d 5985 with hx117_120 | hx117_120
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5935 + 10 * k := ⟨(d - 5935) / 10, by omega, by omega⟩
        exact run_sound _ 5935 k c6_117 hk
      · rcases Nat.lt_or_ge d 6035 with hx118_120 | hx118_120
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5985 + 10 * k := ⟨(d - 5985) / 10, by omega, by omega⟩
          exact run_sound _ 5985 k c6_118 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6035 + 10 * k := ⟨(d - 6035) / 10, by omega, by omega⟩
          exact run_sound _ 6035 k c6_119 hk

private theorem q6_10 {d : ℕ} (hd10 : d % 10 = 5) (hl : 6085 ≤ d) (hd : d < 6685) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 6385 with hx120_132 | hx120_132
  · rcases Nat.lt_or_ge d 6235 with hx120_126 | hx120_126
    · rcases Nat.lt_or_ge d 6135 with hx120_123 | hx120_123
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6085 + 10 * k := ⟨(d - 6085) / 10, by omega, by omega⟩
        exact run_sound _ 6085 k c6_120 hk
      · rcases Nat.lt_or_ge d 6185 with hx121_123 | hx121_123
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6135 + 10 * k := ⟨(d - 6135) / 10, by omega, by omega⟩
          exact run_sound _ 6135 k c6_121 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6185 + 10 * k := ⟨(d - 6185) / 10, by omega, by omega⟩
          exact run_sound _ 6185 k c6_122 hk
    · rcases Nat.lt_or_ge d 6285 with hx123_126 | hx123_126
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6235 + 10 * k := ⟨(d - 6235) / 10, by omega, by omega⟩
        exact run_sound _ 6235 k c6_123 hk
      · rcases Nat.lt_or_ge d 6335 with hx124_126 | hx124_126
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6285 + 10 * k := ⟨(d - 6285) / 10, by omega, by omega⟩
          exact run_sound _ 6285 k c6_124 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6335 + 10 * k := ⟨(d - 6335) / 10, by omega, by omega⟩
          exact run_sound _ 6335 k c6_125 hk
  · rcases Nat.lt_or_ge d 6535 with hx126_132 | hx126_132
    · rcases Nat.lt_or_ge d 6435 with hx126_129 | hx126_129
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6385 + 10 * k := ⟨(d - 6385) / 10, by omega, by omega⟩
        exact run_sound _ 6385 k c6_126 hk
      · rcases Nat.lt_or_ge d 6485 with hx127_129 | hx127_129
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6435 + 10 * k := ⟨(d - 6435) / 10, by omega, by omega⟩
          exact run_sound _ 6435 k c6_127 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6485 + 10 * k := ⟨(d - 6485) / 10, by omega, by omega⟩
          exact run_sound _ 6485 k c6_128 hk
    · rcases Nat.lt_or_ge d 6585 with hx129_132 | hx129_132
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6535 + 10 * k := ⟨(d - 6535) / 10, by omega, by omega⟩
        exact run_sound _ 6535 k c6_129 hk
      · rcases Nat.lt_or_ge d 6635 with hx130_132 | hx130_132
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6585 + 10 * k := ⟨(d - 6585) / 10, by omega, by omega⟩
          exact run_sound _ 6585 k c6_130 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6635 + 10 * k := ⟨(d - 6635) / 10, by omega, by omega⟩
          exact run_sound _ 6635 k c6_131 hk

private theorem q6_11 {d : ℕ} (hd10 : d % 10 = 5) (hl : 6685 ≤ d) (hd : d < 7285) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 6985 with hx132_144 | hx132_144
  · rcases Nat.lt_or_ge d 6835 with hx132_138 | hx132_138
    · rcases Nat.lt_or_ge d 6735 with hx132_135 | hx132_135
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6685 + 10 * k := ⟨(d - 6685) / 10, by omega, by omega⟩
        exact run_sound _ 6685 k c6_132 hk
      · rcases Nat.lt_or_ge d 6785 with hx133_135 | hx133_135
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6735 + 10 * k := ⟨(d - 6735) / 10, by omega, by omega⟩
          exact run_sound _ 6735 k c6_133 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6785 + 10 * k := ⟨(d - 6785) / 10, by omega, by omega⟩
          exact run_sound _ 6785 k c6_134 hk
    · rcases Nat.lt_or_ge d 6885 with hx135_138 | hx135_138
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6835 + 10 * k := ⟨(d - 6835) / 10, by omega, by omega⟩
        exact run_sound _ 6835 k c6_135 hk
      · rcases Nat.lt_or_ge d 6935 with hx136_138 | hx136_138
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6885 + 10 * k := ⟨(d - 6885) / 10, by omega, by omega⟩
          exact run_sound _ 6885 k c6_136 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6935 + 10 * k := ⟨(d - 6935) / 10, by omega, by omega⟩
          exact run_sound _ 6935 k c6_137 hk
  · rcases Nat.lt_or_ge d 7135 with hx138_144 | hx138_144
    · rcases Nat.lt_or_ge d 7035 with hx138_141 | hx138_141
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 6985 + 10 * k := ⟨(d - 6985) / 10, by omega, by omega⟩
        exact run_sound _ 6985 k c6_138 hk
      · rcases Nat.lt_or_ge d 7085 with hx139_141 | hx139_141
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7035 + 10 * k := ⟨(d - 7035) / 10, by omega, by omega⟩
          exact run_sound _ 7035 k c6_139 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7085 + 10 * k := ⟨(d - 7085) / 10, by omega, by omega⟩
          exact run_sound _ 7085 k c6_140 hk
    · rcases Nat.lt_or_ge d 7185 with hx141_144 | hx141_144
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7135 + 10 * k := ⟨(d - 7135) / 10, by omega, by omega⟩
        exact run_sound _ 7135 k c6_141 hk
      · rcases Nat.lt_or_ge d 7235 with hx142_144 | hx142_144
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7185 + 10 * k := ⟨(d - 7185) / 10, by omega, by omega⟩
          exact run_sound _ 7185 k c6_142 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7235 + 10 * k := ⟨(d - 7235) / 10, by omega, by omega⟩
          exact run_sound _ 7235 k c6_143 hk

private theorem q6_12 {d : ℕ} (hd10 : d % 10 = 5) (hl : 7285 ≤ d) (hd : d < 7885) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 7585 with hx144_156 | hx144_156
  · rcases Nat.lt_or_ge d 7435 with hx144_150 | hx144_150
    · rcases Nat.lt_or_ge d 7335 with hx144_147 | hx144_147
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7285 + 10 * k := ⟨(d - 7285) / 10, by omega, by omega⟩
        exact run_sound _ 7285 k c6_144 hk
      · rcases Nat.lt_or_ge d 7385 with hx145_147 | hx145_147
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7335 + 10 * k := ⟨(d - 7335) / 10, by omega, by omega⟩
          exact run_sound _ 7335 k c6_145 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7385 + 10 * k := ⟨(d - 7385) / 10, by omega, by omega⟩
          exact run_sound _ 7385 k c6_146 hk
    · rcases Nat.lt_or_ge d 7485 with hx147_150 | hx147_150
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7435 + 10 * k := ⟨(d - 7435) / 10, by omega, by omega⟩
        exact run_sound _ 7435 k c6_147 hk
      · rcases Nat.lt_or_ge d 7535 with hx148_150 | hx148_150
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7485 + 10 * k := ⟨(d - 7485) / 10, by omega, by omega⟩
          exact run_sound _ 7485 k c6_148 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7535 + 10 * k := ⟨(d - 7535) / 10, by omega, by omega⟩
          exact run_sound _ 7535 k c6_149 hk
  · rcases Nat.lt_or_ge d 7735 with hx150_156 | hx150_156
    · rcases Nat.lt_or_ge d 7635 with hx150_153 | hx150_153
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7585 + 10 * k := ⟨(d - 7585) / 10, by omega, by omega⟩
        exact run_sound _ 7585 k c6_150 hk
      · rcases Nat.lt_or_ge d 7685 with hx151_153 | hx151_153
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7635 + 10 * k := ⟨(d - 7635) / 10, by omega, by omega⟩
          exact run_sound _ 7635 k c6_151 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7685 + 10 * k := ⟨(d - 7685) / 10, by omega, by omega⟩
          exact run_sound _ 7685 k c6_152 hk
    · rcases Nat.lt_or_ge d 7785 with hx153_156 | hx153_156
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7735 + 10 * k := ⟨(d - 7735) / 10, by omega, by omega⟩
        exact run_sound _ 7735 k c6_153 hk
      · rcases Nat.lt_or_ge d 7835 with hx154_156 | hx154_156
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7785 + 10 * k := ⟨(d - 7785) / 10, by omega, by omega⟩
          exact run_sound _ 7785 k c6_154 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7835 + 10 * k := ⟨(d - 7835) / 10, by omega, by omega⟩
          exact run_sound _ 7835 k c6_155 hk

private theorem q6_13 {d : ℕ} (hd10 : d % 10 = 5) (hl : 7885 ≤ d) (hd : d < 8485) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 8185 with hx156_168 | hx156_168
  · rcases Nat.lt_or_ge d 8035 with hx156_162 | hx156_162
    · rcases Nat.lt_or_ge d 7935 with hx156_159 | hx156_159
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7885 + 10 * k := ⟨(d - 7885) / 10, by omega, by omega⟩
        exact run_sound _ 7885 k c6_156 hk
      · rcases Nat.lt_or_ge d 7985 with hx157_159 | hx157_159
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7935 + 10 * k := ⟨(d - 7935) / 10, by omega, by omega⟩
          exact run_sound _ 7935 k c6_157 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 7985 + 10 * k := ⟨(d - 7985) / 10, by omega, by omega⟩
          exact run_sound _ 7985 k c6_158 hk
    · rcases Nat.lt_or_ge d 8085 with hx159_162 | hx159_162
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8035 + 10 * k := ⟨(d - 8035) / 10, by omega, by omega⟩
        exact run_sound _ 8035 k c6_159 hk
      · rcases Nat.lt_or_ge d 8135 with hx160_162 | hx160_162
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8085 + 10 * k := ⟨(d - 8085) / 10, by omega, by omega⟩
          exact run_sound _ 8085 k c6_160 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8135 + 10 * k := ⟨(d - 8135) / 10, by omega, by omega⟩
          exact run_sound _ 8135 k c6_161 hk
  · rcases Nat.lt_or_ge d 8335 with hx162_168 | hx162_168
    · rcases Nat.lt_or_ge d 8235 with hx162_165 | hx162_165
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8185 + 10 * k := ⟨(d - 8185) / 10, by omega, by omega⟩
        exact run_sound _ 8185 k c6_162 hk
      · rcases Nat.lt_or_ge d 8285 with hx163_165 | hx163_165
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8235 + 10 * k := ⟨(d - 8235) / 10, by omega, by omega⟩
          exact run_sound _ 8235 k c6_163 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8285 + 10 * k := ⟨(d - 8285) / 10, by omega, by omega⟩
          exact run_sound _ 8285 k c6_164 hk
    · rcases Nat.lt_or_ge d 8385 with hx165_168 | hx165_168
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8335 + 10 * k := ⟨(d - 8335) / 10, by omega, by omega⟩
        exact run_sound _ 8335 k c6_165 hk
      · rcases Nat.lt_or_ge d 8435 with hx166_168 | hx166_168
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8385 + 10 * k := ⟨(d - 8385) / 10, by omega, by omega⟩
          exact run_sound _ 8385 k c6_166 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8435 + 10 * k := ⟨(d - 8435) / 10, by omega, by omega⟩
          exact run_sound _ 8435 k c6_167 hk

private theorem q6_14 {d : ℕ} (hd10 : d % 10 = 5) (hl : 8485 ≤ d) (hd : d < 9085) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 8785 with hx168_180 | hx168_180
  · rcases Nat.lt_or_ge d 8635 with hx168_174 | hx168_174
    · rcases Nat.lt_or_ge d 8535 with hx168_171 | hx168_171
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8485 + 10 * k := ⟨(d - 8485) / 10, by omega, by omega⟩
        exact run_sound _ 8485 k c6_168 hk
      · rcases Nat.lt_or_ge d 8585 with hx169_171 | hx169_171
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8535 + 10 * k := ⟨(d - 8535) / 10, by omega, by omega⟩
          exact run_sound _ 8535 k c6_169 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8585 + 10 * k := ⟨(d - 8585) / 10, by omega, by omega⟩
          exact run_sound _ 8585 k c6_170 hk
    · rcases Nat.lt_or_ge d 8685 with hx171_174 | hx171_174
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8635 + 10 * k := ⟨(d - 8635) / 10, by omega, by omega⟩
        exact run_sound _ 8635 k c6_171 hk
      · rcases Nat.lt_or_ge d 8735 with hx172_174 | hx172_174
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8685 + 10 * k := ⟨(d - 8685) / 10, by omega, by omega⟩
          exact run_sound _ 8685 k c6_172 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8735 + 10 * k := ⟨(d - 8735) / 10, by omega, by omega⟩
          exact run_sound _ 8735 k c6_173 hk
  · rcases Nat.lt_or_ge d 8935 with hx174_180 | hx174_180
    · rcases Nat.lt_or_ge d 8835 with hx174_177 | hx174_177
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8785 + 10 * k := ⟨(d - 8785) / 10, by omega, by omega⟩
        exact run_sound _ 8785 k c6_174 hk
      · rcases Nat.lt_or_ge d 8885 with hx175_177 | hx175_177
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8835 + 10 * k := ⟨(d - 8835) / 10, by omega, by omega⟩
          exact run_sound _ 8835 k c6_175 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8885 + 10 * k := ⟨(d - 8885) / 10, by omega, by omega⟩
          exact run_sound _ 8885 k c6_176 hk
    · rcases Nat.lt_or_ge d 8985 with hx177_180 | hx177_180
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8935 + 10 * k := ⟨(d - 8935) / 10, by omega, by omega⟩
        exact run_sound _ 8935 k c6_177 hk
      · rcases Nat.lt_or_ge d 9035 with hx178_180 | hx178_180
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 8985 + 10 * k := ⟨(d - 8985) / 10, by omega, by omega⟩
          exact run_sound _ 8985 k c6_178 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 9035 + 10 * k := ⟨(d - 9035) / 10, by omega, by omega⟩
          exact run_sound _ 9035 k c6_179 hk

private theorem q6_15 {d : ℕ} (hd10 : d % 10 = 5) (hl : 9085 ≤ d) (hd : d < 9795) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 9435 with hx180_192 | hx180_192
  · rcases Nat.lt_or_ge d 9255 with hx180_186 | hx180_186
    · rcases Nat.lt_or_ge d 9135 with hx180_183 | hx180_183
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 9085 + 10 * k := ⟨(d - 9085) / 10, by omega, by omega⟩
        exact run_sound _ 9085 k c6_180 hk
      · rcases Nat.lt_or_ge d 9195 with hx181_183 | hx181_183
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9135 + 10 * k := ⟨(d - 9135) / 10, by omega, by omega⟩
          exact run_sound _ 9135 k c6_181 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9195 + 10 * k := ⟨(d - 9195) / 10, by omega, by omega⟩
          exact run_sound _ 9195 k c6_182 hk
    · rcases Nat.lt_or_ge d 9315 with hx183_186 | hx183_186
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9255 + 10 * k := ⟨(d - 9255) / 10, by omega, by omega⟩
        exact run_sound _ 9255 k c6_183 hk
      · rcases Nat.lt_or_ge d 9375 with hx184_186 | hx184_186
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9315 + 10 * k := ⟨(d - 9315) / 10, by omega, by omega⟩
          exact run_sound _ 9315 k c6_184 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9375 + 10 * k := ⟨(d - 9375) / 10, by omega, by omega⟩
          exact run_sound _ 9375 k c6_185 hk
  · rcases Nat.lt_or_ge d 9615 with hx186_192 | hx186_192
    · rcases Nat.lt_or_ge d 9495 with hx186_189 | hx186_189
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9435 + 10 * k := ⟨(d - 9435) / 10, by omega, by omega⟩
        exact run_sound _ 9435 k c6_186 hk
      · rcases Nat.lt_or_ge d 9555 with hx187_189 | hx187_189
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9495 + 10 * k := ⟨(d - 9495) / 10, by omega, by omega⟩
          exact run_sound _ 9495 k c6_187 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9555 + 10 * k := ⟨(d - 9555) / 10, by omega, by omega⟩
          exact run_sound _ 9555 k c6_188 hk
    · rcases Nat.lt_or_ge d 9675 with hx189_192 | hx189_192
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9615 + 10 * k := ⟨(d - 9615) / 10, by omega, by omega⟩
        exact run_sound _ 9615 k c6_189 hk
      · rcases Nat.lt_or_ge d 9735 with hx190_192 | hx190_192
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9675 + 10 * k := ⟨(d - 9675) / 10, by omega, by omega⟩
          exact run_sound _ 9675 k c6_190 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9735 + 10 * k := ⟨(d - 9735) / 10, by omega, by omega⟩
          exact run_sound _ 9735 k c6_191 hk

private theorem q6_16 {d : ℕ} (hd10 : d % 10 = 5) (hl : 9795 ≤ d) (hd : d < 10005) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 9915 with hx192_196 | hx192_196
  · rcases Nat.lt_or_ge d 9855 with hx192_194 | hx192_194
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9795 + 10 * k := ⟨(d - 9795) / 10, by omega, by omega⟩
      exact run_sound _ 9795 k c6_192 hk
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9855 + 10 * k := ⟨(d - 9855) / 10, by omega, by omega⟩
      exact run_sound _ 9855 k c6_193 hk
  · rcases Nat.lt_or_ge d 9975 with hx194_196 | hx194_196
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 9915 + 10 * k := ⟨(d - 9915) / 10, by omega, by omega⟩
      exact run_sound _ 9915 k c6_194 hk
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 3 ∧ d = 9975 + 10 * k := ⟨(d - 9975) / 10, by omega, by omega⟩
      exact run_sound _ 9975 k c6_195 hk

theorem r6 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((6 - 1) * d - 1) ^ 2) (h1 : 10 ^ 27 ≤ pr 6 a d) (h2 : pr 6 a d < 10 ^ 28) (hd : d < 10005) :
    ¬ IsPalindrome (pr 6 a d) := by
  have key : ∃ w, rowb (g6 d) 6 d cl6 w = true := by
    rcases Nat.lt_or_ge d 4885 with hx0_17 | hx0_17
    · rcases Nat.lt_or_ge d 2485 with hx0_8 | hx0_8
      · rcases Nat.lt_or_ge d 1285 with hx0_4 | hx0_4
        · rcases Nat.lt_or_ge d 685 with hx0_2 | hx0_2
          · exact q6_0 hd10 (by omega) (by omega)
          · exact q6_1 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 1885 with hx2_4 | hx2_4
          · exact q6_2 hd10 (by omega) (by omega)
          · exact q6_3 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 3685 with hx4_8 | hx4_8
        · rcases Nat.lt_or_ge d 3085 with hx4_6 | hx4_6
          · exact q6_4 hd10 (by omega) (by omega)
          · exact q6_5 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 4285 with hx6_8 | hx6_8
          · exact q6_6 hd10 (by omega) (by omega)
          · exact q6_7 hd10 (by omega) (by omega)
    · rcases Nat.lt_or_ge d 7285 with hx8_17 | hx8_17
      · rcases Nat.lt_or_ge d 6085 with hx8_12 | hx8_12
        · rcases Nat.lt_or_ge d 5485 with hx8_10 | hx8_10
          · exact q6_8 hd10 (by omega) (by omega)
          · exact q6_9 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 6685 with hx10_12 | hx10_12
          · exact q6_10 hd10 (by omega) (by omega)
          · exact q6_11 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 8485 with hx12_17 | hx12_17
        · rcases Nat.lt_or_ge d 7885 with hx12_14 | hx12_14
          · exact q6_12 hd10 (by omega) (by omega)
          · exact q6_13 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 9085 with hx14_17 | hx14_17
          · exact q6_14 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 9795 with hx15_17 | hx15_17
            · exact q6_15 hd10 (by omega) (by omega)
            · exact q6_16 hd10 (by omega) (by omega)
  obtain ⟨w, hrow⟩ := key
  exact fin_sound e6 cov6 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro a d ha hd10 ha5 hw hs P h1 h2 hpal
  change 10 ^ 27 ≤ ∏ i ∈ range 6, (a + i * d) at h1
  change ∏ i ∈ range 6, (a + i * d) < 10 ^ 28 at h2
  change IsPalindrome (∏ i ∈ range 6, (a + i * d)) at hpal
  rw [← pr_eq] at h1 h2 hpal
  exact r6 ha hd10 ha5 hw h1 h2 hs hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1.result
