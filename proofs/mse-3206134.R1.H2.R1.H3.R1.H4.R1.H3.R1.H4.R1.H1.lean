import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1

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

def cl6 : List (ℕ × ℕ) := [(26, 4), (26, 6), (25, 4), (25, 6), (24, 4), (24, 6)]

theorem cov6 : Cov 6 23 3 cl6 := by
  unfold Cov cl6
  decide +kernel

private theorem c6_0 : run g6 6 cl6 5 [(5, 0x9000000900000090000009000000900000090),
  (15, 0x55900005590000559000055900005590000559),
  (25, 0xf040000f040000f040000f040000f040000f04),
  (35, 0x1d910001d910001d910001d910001d910001d91),
  (45, 0xef236f1452117000310003a30c600031000003100),
  (55, 0xef235614520fe15f341e1dd30ae000495119e47b3),
  (65, 0xef233e14620e515e34061dd30952034ca72bd479a),
  (75, 0xef232514520cd15e33ed1dd307c2034c8e2bc4782),
  (85, 0xef230c14520b415f33d41dd30632024c762bc4769)] = true := by
  decide +kernel

private theorem c6_1 : run g6 6 cl6 95 [(95, 0xef22f3145209b15f33bb1de304a2034c5d2bd4750),
  (105, 0xef22db145208315f33a21de30312034c442bd4737),
  (115, 0xef22c2145206a15f33891dd30192034c2b2bd471e),
  (125, 0xef22a9146205115f33711dd30002034c122bd4705),
  (135, 0xef2291145203915f33581de2fe72034bf92bc46ed)] = true := by
  decide +kernel

private theorem c6_2 : run g6 6 cl6 145 [(145, 0xef2278145202015f333f1dd2fcf2024be12bc46d4),
  (155, 0xef2260145200815e33271dd2fb62034bc82bd46bb),
  (165, 0xef22471451fef15f330e1de2f9d2034baf2bd46a2),
  (175, 0xef222f1451fd715f32f51dd2f852034b962bc468a),
  (185, 0xef22161451fbf15e32dd1dd2f6c2024b7e2bc4671)] = true := by
  decide +kernel

private theorem c6_3 : run g6 6 cl6 195 [(195, 0xef21fe1451fa615f32c41dd2f542034b652bd4658),
  (205, 0xee21e61451f8e15e32ac1dd2f3b2034b4c2bd463f),
  (215, 0xef21cd1451f7615f32931dd2f232034b332bc4627),
  (225, 0xef21b51451f5d15e327b1dd2f0a2034b1b2bd460e),
  (235, 0xee219d1451f4515f32621dd2ef22034b022bd45f5)] = true := by
  decide +kernel

private theorem c6_4 : run g6 6 cl6 245 [(245, 0xef21841451f2d15e324a1dd2ed92034ae92bc45dd),
  (255, 0xef216c1451f1515f32311dd2ec12034ad12bd45c4),
  (265, 0xef21541441efd15e32191dd2ea82034ab82bc45ac),
  (275, 0xef213c1441ee515f32001dd2e902024aa02bd4593),
  (285, 0xee21241441ecd15e31e81dd2e782034a872bc457b)] = true := by
  decide +kernel

private theorem c6_5 : run g6 6 cl6 295 [(295, 0xee210c1441eb515f31cf1dd2e5f2034a6e2bc4562),
  (305, 0xee20f41441e9d15f31b71dd2e472034a562bd4549),
  (315, 0xee20dc1441e8515e319f1dd2e2f2034a3d2bc4531),
  (325, 0xee20c41441e6d15f31861dd2e162034a252bd4518),
  (335, 0xee20ac1441e5515f316e1dd2dfe2034a0c2bc4500)] = true := by
  decide +kernel

private theorem c6_6 : run g6 6 cl6 345 [(345, 0xee20941441e3d15e31561dd2de620349f42bd44e7),
  (355, 0xee207c1451e2515e313e1dd2dce20349db2bc44cf),
  (365, 0xee20641451e0d15f31251dc2db620349c32bc44b7),
  (375, 0xef204c1441df615f310d1dd2d9d20349aa2bd449e),
  (385, 0xef20341441dde15f30f51dd2d8520349922bc4486)] = true := by
  decide +kernel

private theorem c6_7 : run g6 6 cl6 395 [(395, 0xee201d1451dc615e30dd1dd2d6d202497a2bd446d),
  (405, 0xee20051441daf15e30c51dd2d5520349612bc4455),
  (415, 0xef1fed1441d9715e30ad1dd2d3d20249492bc443d),
  (425, 0xee1fd61451d7f15e30951dd2d2520349302bd4424),
  (435, 0xee1fbe1441d6815e307d1dd2d0d20349182bc440c)] = true := by
  decide +kernel

private theorem c6_8 : run g6 6 cl6 445 [(445, 0xef1fa61441d5015f30641dd2cf520249002bc43f4),
  (455, 0xee1f8f1441d3915f304c1dd2cdd20348e72bd43db),
  (465, 0xee1f771431d2215f30341dd2cc520248cf2bc43c3),
  (475, 0xee1f601441d0a15f301c1dd2cad20248b72bc43ab),
  (485, 0xee1f481441cf315e30051dd2c95203489e2bc4393)] = true := by
  decide +kernel

private theorem c6_9 : run g6 6 cl6 495 [(495, 0xee1f311441cdb15e2fed1dc2c7e20348862bc437a),
  (505, 0xee1f191441cc415e2fd51dc2c66202486e2bc4362),
  (515, 0xee1f021431cad15e2fbd1dc2c4e20248562bc434a),
  (525, 0xee1eeb1431c9615e2fa51dc2c36203483d2bc4332),
  (535, 0xee1ed31441c7e15e2f8d1dd2c1e20348252bc431a)] = true := by
  decide +kernel

private theorem c6_10 : run g6 6 cl6 545 [(545, 0xee1ebc1441c6715e2f751dc2c07202480d2bb4302),
  (555, 0xee1ea51431c5015e2f5d1dc2bef20247f52bc42e9),
  (565, 0xed1e8e1431c3915e2f461dc2bd720247dd2bc42d1),
  (575, 0xee1e761431c2215e2f2e1dc2bc020347c42bc42b9),
  (585, 0xee1e5f1431c0b15e2f161dc2ba820347ac2bc42a1)] = true := by
  decide +kernel

private theorem c6_11 : run g6 6 cl6 595 [(595, 0xee1e481431bf415e2efe1dc2b9020247942bc4289),
  (605, 0xee1e311431bdd15d2ee71db2b79202477c2bc4271),
  (615, 0xed1e1a1431bc615e2ecf1dc2b6120247642bc4259),
  (625, 0xed1e031431baf15e2eb71dc2b49202474c2bc4241),
  (635, 0xed1dec1431b9815d2ea01dc2b3220247342bb4229)] = true := by
  decide +kernel

private theorem c6_12 : run g6 6 cl6 645 [(645, 0xed1dd51421b8215e2e881dc2b1a202471c2bb4211),
  (655, 0xed1dbe1421b6b15d2e711db2b0320247042bb41f9),
  (665, 0xed1da71431b5415e2e591dc2aeb20246ec2bb41e1),
  (675, 0xee1d901431b3d15e2e411db2ad420246d42bb41c9),
  (685, 0xed1d7a1421b2715d2e2a1db2abd20246bc2bb41b1)] = true := by
  decide +kernel

private theorem c6_13 : run g6 6 cl6 695 [(695, 0xed1d631421b1015e2e121dc2aa520246a42bc4199),
  (705, 0xed1d4c1431af915d2dfb1db2a8e202468c2bc4181),
  (715, 0xed1d351421ae315e2de31dc2a7620246742bc4169),
  (725, 0xec1d1f1421acc15d2dcc1db2a5f202465c2bb4152),
  (735, 0xed1d081421ab615d2db51db2a4820246442bb413a)] = true := by
  decide +kernel

private theorem c6_14 : run g6 6 cl6 745 [(745, 0xed1cf11421a9f15d2d9d1db2a31202462c2bb4122),
  (755, 0xec1cdb1421a8915d2d861db2a1920246142bb410a),
  (765, 0xed1cc41421a7215e2d6e1db2a0220245fc2bb40f2),
  (775, 0xed1cad1421a5c15d2d571db29eb20245e42ba40db),
  (785, 0xec1c971411a4615d2d401da29d420245cc2bb40c3)] = true := by
  decide +kernel

private theorem c6_15 : run g6 6 cl6 795 [(795, 0xed1c801421a2f15d2d291db29bc20145b52bb40ab),
  (805, 0xec1c6a1411a1915d2d111db29a5202459d2bb4093),
  (815, 0xec1c541411a0315d2cfa1db298e20245852ba407c),
  (825, 0xec1c3d14119ed15d2ce31db2977202456d2bb4064),
  (835, 0xec1c2714019d715c2ccc1da296020245552bb404c)] = true := by
  decide +kernel

private theorem c6_16 : run g6 6 cl6 845 [(845, 0xec1c1114119c015d2cb41da2949201453e2bb4034),
  (855, 0xec1bfa14119aa15d2c9d1da293220145262ba401d),
  (865, 0xec1be4141199415d2c861da291b202450e2bb4005),
  (875, 0xec1bce141197e15d2c6f1da290420244f62ba3fee),
  (885, 0xeb1bb8141196815d2c581da28ed20144df2ba3fd6)] = true := by
  decide +kernel

private theorem c6_17 : run g6 6 cl6 895 [(895, 0xec1ba1141195215c2c411da28d620244c72bb3fbe),
  (905, 0xec1b8b141193c15c2c2a1da28bf20244af2ba3fa7),
  (915, 0xec1b75140192715c2c131da28a820144982ba3f8f),
  (925, 0xec1b5f140191115c2bfc1da289120144802ba3f78),
  (935, 0xec1b4914018fb15c2be51d9287b20144692ba3f60)] = true := by
  decide +kernel

private theorem c6_18 : run g6 6 cl6 945 [(945, 0xec1b3314018e515c2bce1d9286420144512ba3f49),
  (955, 0xec1b1d14018cf15c2bb71d9284d20244392ba3f31),
  (965, 0xec1b0713f18ba15c2ba01da283620144222ba3f1a),
  (975, 0xec1af113f18a415c2b891da281f201440a2ba3f02),
  (985, 0xeb1adc13f188e15c2b721d9280920143f32ba3eeb)] = true := by
  decide +kernel

private theorem c6_19 : run g6 6 cl6 995 [(995, 0xeb1ac613f187915c2b5b1d927f220143db2ba3ed3),
  (1005, 0xeb1ab013f186315c2b451d927db20143c42ba3ebc),
  (1015, 0xeb1a9a13e184e15c2b2e1d927c520143ac2ba3ea4),
  (1025, 0xeb1a8413f183815c2b171d927ae20043952ba3e8d),
  (1035, 0xea1a6f13e182315c2b001d92797201437d2b93e76)] = true := by
  decide +kernel

private theorem c6_20 : run g6 6 cl6 1045 [(1045, 0xeb1a5913f180d15c2ae91d9278120043662ba3e5e),
  (1055, 0xeb1a4313e17f815b2ad31d9276a201434e2b93e47),
  (1065, 0xea1a2e13f17e215c2abc1d8275420143372b93e30),
  (1075, 0xeb1a1813e17cd15c2aa51d9273d201431f2ba3e18),
  (1085, 0xea1a0313e17b815b2a8f1d8272720143082b93e01)] = true := by
  decide +kernel

private theorem c6_21 : run g6 6 cl6 1095 [(1095, 0xea19ed13d17a315c2a781d9271020142f02b93dea),
  (1105, 0xea19d813e178d15c2a611d826fa20142d92b93dd3),
  (1115, 0xea19c213e177815b2a4b1d926e320042c22b93dbb),
  (1125, 0xea19ad13d176315c2a341d826cd20142aa2b93da4),
  (1135, 0xea199713d174e15b2a1e1d826b720142932b93d8d)] = true := by
  decide +kernel

private theorem c6_22 : run g6 6 cl6 1145 [(1145, 0xea198213d173915b2a071d826a0200427c2b93d76),
  (1155, 0xe9196d13d172415b29f11d8268a20142642b93d5e),
  (1165, 0xe9195813c170f15b29da1d72674201424d2b93d47),
  (1175, 0xea194213c16fa15b29c41d8265d20042362b93d30),
  (1185, 0xe9192d13c16e515b29ad1d82647200421f2b93d19)] = true := by
  decide +kernel

private theorem c6_23 : run g6 6 cl6 1195 [(1195, 0xe9191813c16d015b29971d7263120142072b83d02),
  (1205, 0xe9190313c16bb15a29811d7261b20041f02b83ceb),
  (1215, 0xe918ee13c16a615b296a1d7260520041d92b83cd4),
  (1225, 0xe818d913c169115b29541d725ee20041c22b83cbd),
  (1235, 0xe818c413b167d15a293e1d725d820041ab2b83ca6)] = true := by
  decide +kernel

private theorem c6_24 : run g6 6 cl6 1245 [(1245, 0xe818af13b166815b29271d725c220041932b83c8f),
  (1255, 0xe8189a13c165315a29111d725ac200417c2b83c78),
  (1265, 0xe8188513b163f15a28fb1d7259620041652b83c61),
  (1275, 0xe8187013b162a15b28e41d62580200414e2b83c4a),
  (1285, 0xe8185b13b161515a28ce1d6256a20041372b73c33)] = true := by
  decide +kernel

private theorem c6_25 : run g6 6 cl6 1295 [(1295, 0xe8184613a160115a28b81d6255420041202b73c1c),
  (1305, 0xe8183113b15ec15a28a21d6253e1ff41092b73c05),
  (1315, 0xe8181c13a15d815a288c1d625281ff40f22b73bee),
  (1325, 0xe7180813b15c315a28761d625121ff40db2b73bd7),
  (1335, 0xe817f313a15af15928601d624fc1ff40c42b73bc0)] = true := by
  decide +kernel

private theorem c6_26 : run g6 6 cl6 1345 [(1345, 0xe817de139159b15a28491d624e61ff40ad2b83ba9),
  (1355, 0xe717ca13a158615a28331d524d11ff40962b83b92),
  (1365, 0xe717b5139157215a281d1d524bb1ff407f2b83b7b),
  (1375, 0xe817a0139155e15a28071d524a51ff40682b83b64),
  (1385, 0xe7178c139154a15a27f11d5248f1ff40512b73b4e)] = true := by
  decide +kernel

private theorem c6_27 : run g6 6 cl6 1395 [(1395, 0xe71777139153515a27db1d524791ff403a2b73b37),
  (1405, 0xe71763139152115a27c51d524641ff40232b73b20),
  (1415, 0xe7174e139150d15a27af1d5244e1ff400c2b73b09),
  (1425, 0xe7173a13814f9159279a1d524381ff3ff52b63af3),
  (1435, 0xe6172613814e515927841d424231ff3fde2b73adc)] = true := by
  decide +kernel

private theorem c6_28 : run g6 6 cl6 1445 [(1445, 0xe7171113814d1159276e1d4240d1ff3fc72b73ac5),
  (1455, 0xe616fd13814bd15927581d523f71ff3fb02b73aae),
  (1465, 0xe616e913814a915927421d423e21fe3f9a2b63a98),
  (1475, 0xe616d41371495159272c1d423cc1ff3f832b63a81),
  (1485, 0xe616c0137148115827171d423b71ff3f6c2b73a6a)] = true := by
  decide +kernel

private theorem c6_29 : run g6 6 cl6 1495 [(1495, 0xe616ac137146d15827011d423a11ff3f552b63a54),
  (1505, 0xe51698136145a15926eb1d3238c1ff3f3e2b63a3d),
  (1515, 0xe51684136144615926d51d423761fe3f282b63a27),
  (1525, 0xe51670136143215826c01d323611fe3f112b63a10),
  (1535, 0xe5165c137141e15826aa1d4234b1ff3efa2b639f9)] = true := by
  decide +kernel

private theorem c6_30 : run g6 6 cl6 1545 [(1545, 0xe51648136140b15926941d323361ff3ee32b639e3),
  (1555, 0xe5163413613f7158267f1d323211fe3ecd2b639cc),
  (1565, 0xe5162013513e415826691d3230b1fe3eb62b539b6),
  (1575, 0xe4160c13513d015826541d322f61ff3e9f2b6399f),
  (1585, 0xe415f813513bd158263e1d222e11fe3e892b53989)] = true := by
  decide +kernel

private theorem c6_31 : run g6 6 cl6 1595 [(1595, 0xe415e413513a915726291d322cb1fe3e722b63972),
  (1605, 0xe515d0134139615826131d222b61fe3e5b2b5395c),
  (1615, 0xe515bc135138215725fe1d222a11fe3e452b53945),
  (1625, 0xe415a9134136f15825e81d2228c1fe3e2e2b5392f),
  (1635, 0xe41595134135c15725d31d222761fd3e182b53918)] = true := by
  decide +kernel

private theorem c6_32 : run g6 6 cl6 1645 [(1645, 0xe41581134134815825bd1d222611fe3e012b53902),
  (1655, 0xe3156e134133515725a81d2224c1fe3dea2b438ec),
  (1665, 0xe4155a133132215725931d122371fe3dd42b538d5),
  (1675, 0xe41546133130f157257d1d122221fe3dbd2b538bf),
  (1685, 0xe3153313212fc15725681d1220d1fd3da72b438a9)] = true := by
  decide +kernel

private theorem c6_33 : run g6 6 cl6 1695 [(1695, 0xe3151f13312e815625531d121f81fe3d902b53892),
  (1705, 0xe3150c13312d5157253d1d121e31fd3d7a2b4387c),
  (1715, 0xe314f813312c215725281d121ce1fe3d632b43866),
  (1725, 0xe314e513212af15625131d021b91fd3d4d2b5384f),
  (1735, 0xe214d2132129c15624fe1d021a41fe3d362b43839)] = true := by
  decide +kernel

private theorem c6_34 : run g6 6 cl6 1745 [(1745, 0xe314be132128915724e81d0218f1fd3d202b43823),
  (1755, 0xe214ab131127715624d31d0217a1fd3d0a2b4380d),
  (1765, 0xe21498131126415624be1d021651fd3cf32b337f7),
  (1775, 0xe11485131125115624a91d021501fd3cdd2b437e0),
  (1785, 0xe21471131123e15624941cf213c1fc3cc72b437ca)] = true := by
  decide +kernel

private theorem c6_35 : run g6 6 cl6 1795 [(1795, 0xe2145e131122b156247f1cf21271fd3cb02b337b4),
  (1805, 0xe1144b1301219155246a1cf21121fd3c9a2b3379e),
  (1815, 0xe11438130120615524551cf20fd1fc3c842b33788),
  (1825, 0xe1142513011f315524401d020e81fd3c6d2b33772),
  (1835, 0xe1141212f11e1155242b1cf20d41fd3c572b2375c)] = true := by
  decide +kernel

private theorem c6_36 : run g6 6 cl6 1845 [(1845, 0xe113ff12f11ce15524161cf20bf1fc3c412b33745),
  (1855, 0xe113ec12f11bc15524011cf20aa1fd3c2a2b3372f),
  (1865, 0xe013d912f11a915523ec1ce20961fd3c142b33719),
  (1875, 0xe013c612e119715523d71ce20811fc3bfe2b33703),
  (1885, 0xe013b312f118415523c21ce206d1fc3be82b336ed)] = true := by
  decide +kernel

private theorem c6_37 : run g6 6 cl6 1895 [(1895, 0xe013a012e117215523ad1ce20581fc3bd22b336d7),
  (1905, 0xdf138e12d116015523981cd20441fc3bbb2b236c1),
  (1915, 0xdf137b12d114e15423841ce202f1fc3ba52b236ab),
  (1925, 0xe0136812d113b154236f1cd201b1fc3b8f2b23695),
  (1935, 0xdf135612d1129154235a1cd20061fc3b792b2367f)] = true := by
  decide +kernel

private theorem c6_38 : run g6 6 cl6 1945 [(1945, 0xdf134312c111715423451cd1ff21fc3b632b1366a),
  (1955, 0xdf133012c110515423311cd1fdd1fb3b4d2b13654),
  (1965, 0xde131e12c10f3154231c1cd1fc91fb3b372b1363e),
  (1975, 0xdf130b12b10e115423071cd1fb41fc3b202b13628),
  (1985, 0xde12f912b10cf15422f21cc1fa01fc3b0a2b13612)] = true := by
  decide +kernel

private theorem c6_39 : run g6 6 cl6 1995 [(1995, 0xde12e612b10bd15422de1cc1f8c1fc3af42b135fc),
  (2005, 0xde12d412b10ab15422c91cc1f781fc3ade2b135e6),
  (2015, 0xde12c112a109915322b51cc1f631fc3ac82b035d1),
  (2025, 0xde12af12a108715322a01cc1f4f1fc3ab22b135bb),
  (2035, 0xdd129d12a1075153228c1cb1f3b1fb3a9c2b135a5)] = true := by
  decide +kernel

private theorem c6_40 : run g6 6 cl6 2045 [(2045, 0xde128a12a106315322771cb1f271fb3a862b1358f),
  (2055, 0xdd127812a105115322631cc1f121fb3a702b0357a),
  (2065, 0xdd12661291040153224e1cb1efe1fb3a5a2b03564),
  (2075, 0xdc1254129102e152223a1cb1eea1fa3a452b0354e),
  (2085, 0xdd1241129101c15322251cb1ed61fa3a2f2b03538)] = true := by
  decide +kernel

private theorem c6_41 : run g6 6 cl6 2095 [(2095, 0xdd122f128100b15222111ca1ec21fa3a192b03523),
  (2105, 0xdc121d1280ff915321fc1ca1eae1fa3a032b0350d),
  (2115, 0xdc120b1280fe815221e81ca1e9a1fa39ed2b034f7),
  (2125, 0xdc11f91280fd615221d41ca1e861fb39d72af34e2),
  (2135, 0xdc11e71270fc515221bf1ca1e721fb39c12b034cc)] = true := by
  decide +kernel

private theorem c6_42 : run g6 6 cl6 2145 [(2145, 0xdc11d51270fb315221ab1c91e5e1fb39ab2af34b7),
  (2155, 0xdc11c31270fa215221971c91e4a1fa39962af34a1),
  (2165, 0xdc11b11260f9115121831c91e361fa39802b0348b),
  (2175, 0xdb11a01260f7f152216e1c91e221fa396a2af3476),
  (2185, 0xdb118e1260f6e152215a1c81e0f1fa39542af3460)] = true := by
  decide +kernel

private theorem c6_43 : run g6 6 cl6 2195 [(2195, 0xdb117c1250f5d15121461c81dfb1f9393f2af344b),
  (2205, 0xdb116a1250f4c15121321c81de71fa39292af3435),
  (2215, 0xda11591240f3b151211e1c81dd31fa39132ae3420),
  (2225, 0xda11471250f29150210a1c81dbf1fa38fd2af340a),
  (2235, 0xda11351250f1815020f61c71dac1f938e82ae33f5)] = true := by
  decide +kernel

private theorem c6_44 : run g6 6 cl6 2245 [(2245, 0xd911241240f0715120e11c71d981fa38d22ae33e0),
  (2255, 0xd911121240ef615120cd1c71d841fa38bc2ae33ca),
  (2265, 0xd911011240ee515120b91c71d711f938a72ad33b5),
  (2275, 0xd910ef1220ed515120a51c71d5d1f938912ae339f),
  (2285, 0xd810de1220ec415120911c71d491f9387c2ad338a)] = true := by
  decide +kernel

private theorem c6_45 : run g6 6 cl6 2295 [(2295, 0xd910cc1220eb314f207e1c61d361f938662ad3375),
  (2305, 0xd810bb1220ea214f206a1c61d221f938502ad335f),
  (2315, 0xd810aa1220e9114f20561c61d0f1f9383b2ad334a),
  (2325, 0xd810981210e8114f20421c61cfb1f938252ad3335),
  (2335, 0xd810871210e7014f202e1c51ce81f838102ad331f)] = true := by
  decide +kernel

private theorem c6_46 : run g6 6 cl6 2345 [(2345, 0xd710761210e5f14f201a1c61cd41f937fa2ad330a),
  (2355, 0xd710651200e4f14f20061c51cc11f837e52ac32f5),
  (2365, 0xd610541200e3e14f1ff31c51cad1f937cf2ac32e0),
  (2375, 0xd7104211f0e2e14f1fdf1c51c9a1f837ba2ad32ca),
  (2385, 0xd7103111f0e1d14f1fcb1c41c871f837a42ac32b5)] = true := by
  decide +kernel

private theorem c6_47 : run g6 6 cl6 2395 [(2395, 0xd7102011f0e0d14f1fb71c51c731f8378f2ac32a0),
  (2405, 0xd6100f11f0dfc14e1fa41c41c601f837792ac328b),
  (2415, 0xd60ffe11e0dec14e1f901c41c4d1f837642ab3276),
  (2425, 0xd60fed11d0ddc14e1f7c1c31c3a1f7374f2ab3261),
  (2435, 0xd60fdc11e0dcb14e1f691c41c261f837392ac324b)] = true := by
  decide +kernel

private theorem c6_48 : run g6 6 cl6 2445 [(2445, 0xd50fcc11d0dbb14e1f551c31c131f837242ac3236),
  (2455, 0xd50fbb11d0dab14d1f421c31c001f7370f2ab3221),
  (2465, 0xd50faa11c0d9b14e1f2e1c31bed1f836f92ab320c),
  (2475, 0xd50f9911c0d8b14e1f1a1c21bda1f736e42ab31f7),
  (2485, 0xd50f8811b0d7b14d1f071c21bc71f736cf2ab31e2)] = true := by
  decide +kernel

private theorem c6_49 : run g6 6 cl6 2495 [(2495, 0xd40f7811b0d6b14e1ef31c31bb31f736b92ab31cd),
  (2505, 0xd40f6711b0d5b14d1ee01c21ba01f736a42aa31b8),
  (2515, 0xd30f5711a0d4b14c1ecd1c21b8d1f7368f2aa31a3),
  (2525, 0xd30f4611a0d3b14d1eb91c21b7a1f6367a2aa318e),
  (2535, 0xd30f3511a0d2b14c1ea61c21b671f736642aa3179)] = true := by
  decide +kernel

private theorem c6_50 : run g6 6 cl6 2545 [(2545, 0xd30f251190d1b14d1e921c11b541f7364f2aa3164),
  (2555, 0xd30f141190d0b14c1e7f1c01b421f6363a2aa314f),
  (2565, 0xd20f041190cfb14c1e6c1c01b2f1f636252aa313a),
  (2575, 0xd20ef41180cec14c1e581c01b1c1f636102aa3125),
  (2585, 0xd20ee31180cdc14c1e451c01b091f735fa2a93111)] = true := by
  decide +kernel

private theorem c6_51 : run g6 6 cl6 2595 [(2595, 0xd20ed31180ccc14b1e321c01af61f635e52a930fc),
  (2605, 0xd10ec31170cbd14b1e1f1c01ae31f635d02a930e7),
  (2615, 0xd20eb21170cad14c1e0b1c01ad01f635bb2a930d2),
  (2625, 0xd10ea21160c9e14b1df81bf1abe1f635a62a930bd),
  (2635, 0xd10e921160c8e14b1de51bf1aab1f635912a930a8)] = true := by
  decide +kernel

private theorem c6_52 : run g6 6 cl6 2645 [(2645, 0xd00e821150c7f14b1dd21bf1a981f5357c2a83094),
  (2655, 0xd00e721160c6f14b1dbf1be1a861f535672a8307f),
  (2665, 0xd00e621150c6014a1dac1be1a731f535522a8306a),
  (2675, 0xcf0e521140c5114a1d991be1a601f5353d2a83055),
  (2685, 0xcf0e421140c4214a1d861bd1a4e1f535282a73041)] = true := by
  decide +kernel

private theorem c6_53 : run g6 6 cl6 2695 [(2695, 0xcf0e321140c3214a1d731bd1a3b1f535132a7302c),
  (2705, 0xcf0e221130c2314a1d601bd1a291f534fe2a83017),
  (2715, 0xcf0e121130c141491d4d1bd1a161f534e92a73003),
  (2725, 0xcf0e021120c051491d3a1bc1a041f534d42a72fee),
  (2735, 0xce0df31120bf61491d271bc19f11f534bf2a72fd9)] = true := by
  decide +kernel

private theorem c6_54 : run g6 6 cl6 2745 [(2745, 0xce0de31110be71491d141bc19df1f534aa2a62fc5),
  (2755, 0xce0dd31110bd81491d011bc19cc1f534952a72fb0),
  (2765, 0xce0dc31110bc91491cee1bb19ba1f534802a62f9c),
  (2775, 0xcd0db41100bba1491cdb1bc19a71f5346b2a62f87),
  (2785, 0xcd0da41100bab1481cc91bb19951f434572a62f72)] = true := by
  decide +kernel

private theorem c6_55 : run g6 6 cl6 2795 [(2795, 0xcc0d951100b9c1481cb61bb19831f434422a62f5e),
  (2805, 0xcc0d8510f0b8e1481ca31ba19711f4342d2a62f49),
  (2815, 0xcc0d7610f0b7f1481c901ba195e1f434182a52f35),
  (2825, 0xcc0d6610e0b701471c7e1ba194c1f434032a62f20),
  (2835, 0xcb0d5710d0b621481c6b1b9193a1f333ef2a52f0c)] = true := by
  decide +kernel

private theorem c6_56 : run g6 6 cl6 2845 [(2845, 0xcc0d4710d0b531481c581b919281f333da2a42ef8),
  (2855, 0xcb0d3810d0b441471c461ba19151f333c52a52ee3),
  (2865, 0xca0d2910c0b361471c331b919031f433b02a42ecf),
  (2875, 0xcb0d1910c0b271471c201b918f11f3339c2a52eba),
  (2885, 0xca0d0a10c0b191471c0e1b818df1f333872a42ea6)] = true := by
  decide +kernel

private theorem c6_57 : run g6 6 cl6 2895 [(2895, 0xca0cfb10b0b0b1471bfb1b818cd1f333722a42e92),
  (2905, 0xc90cec10b0afc1461be91b818bb1f2335e2a42e7d),
  (2915, 0xc90cdd10a0aee1471bd61b818a91f333492a42e69),
  (2925, 0xc90cce1090ae01461bc41b718971f333342a32e55),
  (2935, 0xc80cbf10a0ad11461bb11b718851f233202a42e40)] = true := by
  decide +kernel

private theorem c6_58 : run g6 6 cl6 2945 [(2945, 0xc80cb01090ac31461b9f1b718731f2330b2a32e2c),
  (2955, 0xc80ca11090ab51461b8c1b718611f232f72a32e18),
  (2965, 0xc80c921080aa71461b7a1b6184f1f232e22a32e03),
  (2975, 0xc80c831080a991451b681b6183d1f232cd2a32def),
  (2985, 0xc70c741070a8b1451b551b5182c1f232b92a22ddb)] = true := by
  decide +kernel

private theorem c6_59 : run g6 6 cl6 2995 [(2995, 0xc70c651070a7d1451b431b5181a1f232a42a22dc7),
  (3005, 0xc60c571060a6f1451b311b518081f132902a22db3),
  (3015, 0xc60c481060a611451b1e1b517f61f2327b2a22d9e),
  (3025, 0xc60c391060a531451b0c1b417e51f132672a22d8a),
  (3035, 0xc50c2b1050a451441afa1b417d31f232522a22d76)] = true := by
  decide +kernel

private theorem c6_60 : run g6 6 cl6 3045 [(3045, 0xc50c1c1040a381441ae81b417c11f1323e2a12d62),
  (3055, 0xc60c0d1040a2a1441ad61b317b01f1322a2a12d4e),
  (3065, 0xc50bff1040a1c1431ac41b3179e1f132152a12d3a),
  (3075, 0xc50bf01030a0f1441ab11b3178c1f132012a12d26),
  (3085, 0xc40be21030a011441a9f1b2177b1f131ec2a02d12)] = true := by
  decide +kernel

private theorem c6_61 : run g6 6 cl6 3095 [(3095, 0xc40bd410209f41431a8d1b317691f131d82a02cfe),
  (3105, 0xc40bc510209e61431a7b1b217581f031c42a02cea),
  (3115, 0xc30bb710109d91431a691b217461f131af2a02cd6),
  (3125, 0xc30ba910109cb1431a571b117351f0319b2a02cc2),
  (3135, 0xc30b9a10009be1431a451b217231f0318729f2cae)] = true := by
  decide +kernel

private theorem c6_62 : run g6 6 cl6 3145 [(3145, 0xc30b8c10009b01421a331b117121f0317229f2c9a),
  (3155, 0xc20b7e0ff09a31421a211b117001f0315e29f2c86),
  (3165, 0xc20b700fe09961421a0f1b016ef1f0314a29f2c72),
  (3175, 0xc10b620fe098914119fe1b016de1ef313629f2c5e),
  (3185, 0xc10b540fd097c14119ec1b016cc1f0312129f2c4a)] = true := by
  decide +kernel

private theorem c6_63 : run g6 6 cl6 3195 [(3195, 0xc10b460fe096e14119da1b016bb1ef310d29f2c36),
  (3205, 0xc00b380fd096114119c81af16aa1ef30f929f2c22),
  (3215, 0xc00b2a0fc095414119b61af16991ef30e529e2c0f),
  (3225, 0xc00b1c0fc094714019a51af16871ef30d129e2bfb),
  (3235, 0xc00b0e0fb093a14019931af16761ef30bc29e2be7)] = true := by
  decide +kernel

private theorem c6_64 : run g6 6 cl6 3245 [(3245, 0xbf0b000fa092e14019811ae16651ef30a829e2bd3),
  (3255, 0xbe0af30fa0921140196f1ae16541ef309429e2bbf),
  (3265, 0xbe0ae50f90914140195e1ad16431ef308029d2bac),
  (3275, 0xbe0ad70f90907140194c1ad16321ee306c29d2b98),
  (3285, 0xbe0ac90f908fa13f193b1ac16211ee305829d2b84)] = true := by
  decide +kernel

private theorem c6_65 : run g6 6 cl6 3295 [(3295, 0xbd0abc0f808ee13f19291ac16101ee304429c2b71),
  (3305, 0xbd0aae0f708e113f19171ac15ff1ee303029c2b5d),
  (3315, 0xbd0aa10f608d513f19061ac15ee1ee301c29c2b49),
  (3325, 0xbd0a930f608c813f18f41ab15dd1ed300829b2b36),
  (3335, 0xbc0a860f608bb13e18e31ab15cc1ed2ff429c2b22)] = true := by
  decide +kernel

private theorem c6_66 : run g6 6 cl6 3345 [(3345, 0xbc0a780f508af13f18d11ab15bb1ed2fe029c2b0e),
  (3355, 0xbc0a6b0f408a313e18c01ab15aa1ed2fcc29b2afb),
  (3365, 0xbb0a5e0f4089613d18af1aa15991ed2fb829b2ae7),
  (3375, 0xbb0a500f4088a13e189d1a915891ed2fa429a2ad4),
  (3385, 0xbb0a430f3087e13d188c1a915781ed2f9029b2ac0)] = true := by
  decide +kernel

private theorem c6_67 : run g6 6 cl6 3395 [(3395, 0xba0a360f3087113e187a1a915671ed2f7c29a2aad),
  (3405, 0xba0a290f2086513d18691a915561ed2f6829a2a99),
  (3415, 0xb90a1c0f2085913d18581a815461ed2f5429a2a86),
  (3425, 0xb90a0f0f1084d13c18471a815351ec2f4129a2a72),
  (3435, 0xb80a020f0084113d18351a815241ec2f2d2992a5f)] = true := by
  decide +kernel

private theorem c6_68 : run g6 6 cl6 3445 [(3445, 0xb809f50f0083513c18241a715141ec2f1929a2a4b),
  (3455, 0xb809e80ef082913c18131a715031ec2f052992a38),
  (3465, 0xb709db0ef081d13b18021a614f31ec2ef12992a24),
  (3475, 0xb709ce0ee081113b17f11a614e21ec2edd2992a11),
  (3485, 0xb709c10ee080513b17e01a614d21eb2eca29829fe)] = true := by
  decide +kernel

private theorem c6_69 : run g6 6 cl6 3495 [(3495, 0xb709b40ed07f913b17ce1a614c11eb2eb629829ea),
  (3505, 0xb709a70ec07ee13b17bd1a514b11eb2ea229829d7),
  (3515, 0xb6099b0ec07e213b17ac1a514a01eb2e8f29729c4),
  (3525, 0xb5098e0ec07d613b179b1a414901eb2e7b29829b0),
  (3535, 0xb509810ea07cb13a178a1a5147f1eb2e67297299d)] = true := by
  decide +kernel

private theorem c6_70 : run g6 6 cl6 3545 [(3545, 0xb509750ea07bf13a17791a4146f1eb2e53297298a),
  (3555, 0xb509680e907b413a17681a3145f1ea2e402972976),
  (3565, 0xb4095c0e907a813a17571a4144e1eb2e2c2972963),
  (3575, 0xb4094f0e8079d13917471a3143e1ea2e192962950),
  (3585, 0xb309430e8079113917361a2142e1ea2e05296293d)] = true := by
  decide +kernel

private theorem c6_71 : run g6 6 cl6 3595 [(3595, 0xb309360e7078613917251a2141e1ea2df1296292a),
  (3605, 0xb3092a0e6077b13917141a2140d1ea2dde2962916),
  (3615, 0xb2091e0e6076f13917031a213fd1ea2dca2962903),
  (3625, 0xb109120e6076413916f21a113ed1e92db729528f0),
  (3635, 0xb209050e5075913816e21a113dd1ea2da329528dd)] = true := by
  decide +kernel

private theorem c6_72 : run g6 6 cl6 3645 [(3645, 0xb108f90e4074e13816d11a013cd1e92d9029528ca),
  (3655, 0xb108ed0e3074313816c01a013bd1e92d7c29428b7),
  (3665, 0xb008e10e3073813716b01a013ad1e92d6929428a4),
  (3675, 0xb008d50e2072d137169f19f139d1e92d552942891),
  (3685, 0xaf08c90e20722137168e19f138d1e82d42294287e)] = true := by
  decide +kernel

private theorem c6_73 : run g6 6 cl6 3695 [(3695, 0xaf08bd0e10717136167e19f137d1e92d2e293286b),
  (3705, 0xaf08b10e1070c136166d19e136d1e82d1b2932858),
  (3715, 0xae08a50e00701136165d19e135d1e82d082932845),
  (3725, 0xae08990e006f6136164c19e134d1e82cf42932832),
  (3735, 0xae088d0df06ec135163c19d133e1e82ce1293281f),
  (3745, 0xad08820de06e1135162b19d132e1e82ccd292280c)] = true := by
  decide +kernel

private theorem c6_74 : run g6 6 cl6 3755 [(3755, 0xad08760de06d6135161b19c131e1e82cba29227f9),
  (3765, 0xac086a0dd06cc135160a19c130e1e72ca729227e6),
  (3775, 0xac085e0dd06c113415fa19b12ff1e72c9429227d3),
  (3785, 0xab08530dc06b713415ea19b12ef1e72c8029227c0),
  (3795, 0xab08470dc06ac13415d919b12df1e72c6d29227ad),
  (3805, 0xab083c0da06a213415c919a12d01e72c5a292279a)] = true := by
  decide +kernel

private theorem c6_75 : run g6 6 cl6 3815 [(3815, 0xab08300da069713315b919a12c01e72c462912788),
  (3825, 0xaa08250da068d13415a819a12b01e72c332912775),
  (3835, 0xaa08190d90683133159819912a11e62c202912762),
  (3845, 0xa9080e0d80679133158819912911e62c0d291274f),
  (3855, 0xa908030d8066e132157819812821e62bfa290273d),
  (3865, 0xa807f80d70664132156819812721e62be6290272a)] = true := by
  decide +kernel

private theorem c6_76 : run g6 6 cl6 3875 [(3875, 0xa807ec0d6065a132155719812631e62bd32902717),
  (3885, 0xa807e10d60650132154719812531e62bc02902704),
  (3895, 0xa707d60d50646132153719712441e62bad28f26f2),
  (3905, 0xa707cb0d5063c131152719612351e52b9a28f26df),
  (3915, 0xa607c00d40632131151719712251e52b8728f26cc),
  (3925, 0xa607b50d30628131150719612161e52b7428e26ba)] = true := by
  decide +kernel

private theorem c6_77 : run g6 6 cl6 3935 [(3935, 0xa507aa0d2061f13114f719512071e52b6128e26a7),
  (3945, 0xa5079f0d2061513014e719511f81e42b4e28e2695),
  (3955, 0xa507940d1060b13014d719511e81e42b3b28e2682),
  (3965, 0xa407890d1060113014c719411d91e42b2828d2670),
  (3975, 0xa4077e0d005f813014b719411ca1e42b1528d265d),
  (3985, 0xa307740cf05ee12f14a819311bb1e42b0228d264a)] = true := by
  decide +kernel

private theorem c6_78 : run g6 6 cl6 3995 [(3995, 0xa307690cf05e412f149819311ac1e42aef28d2638),
  (4005, 0xa3075e0ce05db12f1488192119d1e42adc28d2625),
  (4015, 0xa307530ce05d112f1478192118e1e42ac928c2613),
  (4025, 0xa107490cd05c812f1468191117f1e32ab628b2601),
  (4035, 0xa1073e0cc05bf12e145919111701e32aa328c25ee),
  (4045, 0xa107340cc05b512e144919111611e32a9028b25dc)] = true := by
  decide +kernel

private theorem c6_79 : run g6 6 cl6 4055 [(4055, 0xa107290cb05ac12e143919011521e32a7d28b25c9),
  (4065, 0xa0071f0ca05a312d142a19011431e22a6b28b25b7),
  (4075, 0xa007140c9059a12d141a19011341e22a5828a25a5),
  (4085, 0x9f070a0c9059012d140a18f11251e22a4528b2592),
  (4095, 0x9e07000c8058712c13fb18f11161e22a3228a2580),
  (4105, 0x9e06f60c8057e12c13eb18f11071e22a1f289256e)] = true := by
  decide +kernel

private theorem c6_80 : run g6 6 cl6 4115 [(4115, 0x9e06eb0c7057512c13dc18e10f91e22a0d28a255b),
  (4125, 0x9d06e10c6056c12c13cc18d10ea1e229fa2892549),
  (4135, 0x9d06d70c6056312b13bd18d10db1e229e72892537),
  (4145, 0x9c06cd0c5055a12b13ad18d10cc1e129d52882525),
  (4155, 0x9c06c30c4055112b139e18c10be1e129c22892512),
  (4165, 0x9b06b90c3054912a138f18c10af1e129af2882500)] = true := by
  decide +kernel

private theorem c6_81 : run g6 6 cl6 4175 [(4175, 0x9b06af0c3054012a137f18b10a11e1299c28824ee),
  (4185, 0x9b06a50c2053712a137018b10921e1298a28724dc),
  (4195, 0x9a069b0c2052e129136118b10831e1297728724ca),
  (4205, 0x9a06910c0052612a135118a10751e0296528824b7),
  (4215, 0x9a06870c0051d129134218a10661e0295228724a5),
  (4225, 0x98067e0bf0515129133318910581e0293f2872493)] = true := by
  decide +kernel

private theorem c6_82 : run g6 6 cl6 4235 [(4235, 0x9806740bf050c1281324188104a1e0292d2862481),
  (4245, 0x98066a0be05041291314189103b1e0291a286246f),
  (4255, 0x9806600be04fb1281305188102d1df2908286245d),
  (4265, 0x9706570bc04f312812f6188101e1e028f5285244b),
  (4275, 0x97064d0bb04eb12712e718710101df28e32852439),
  (4285, 0x9606440bb04e212712d818610021df28d02852427)] = true := by
  decide +kernel

private theorem c6_83 : run g6 6 cl6 4295 [(4295, 0x96063a0bb04da12712c91860ff41df28be2852415),
  (4305, 0x9506310ba04d212612ba1860fe51df28ab2842403),
  (4315, 0x9506270b904ca12612ab1850fd71de289928423f1),
  (4325, 0x95061e0b804c2126129c1850fc91df288628423df),
  (4335, 0x9406150b804b9126128d1840fbb1de287428423cd),
  (4345, 0x93060c0b804b1125127e1840fad1de286228423bb)] = true := by
  decide +kernel

private theorem c6_84 : run g6 6 cl6 4355 [(4355, 0x9306020b704a9125126f1830f9f1de284f28423a9),
  (4365, 0x9305f90b604a112512601830f911dd283d2822398),
  (4375, 0x9205f00b5049a12512511820f831dd282b2822386),
  (4385, 0x9205e70b4049212412431820f751dd28182822374),
  (4395, 0x9105de0b4048a12412341810f671dd28062822362),
  (4405, 0x9105d50b3048212412251810f591dd27f42822350)] = true := by
  decide +kernel

private theorem c6_85 : run g6 6 cl6 4415 [(4415, 0x9005cc0b3047a12412161800f4b1dd27e1281233f),
  (4425, 0x9005c30b1047312312081800f3d1dd27cf281232d),
  (4435, 0x8f05ba0b1046b12311f91800f2f1dc27bd281231b),
  (4445, 0x8f05b10b1046312311ea1800f211dc27ab2812309),
  (4455, 0x8f05a80af045c12211dc17f0f131dc279828022f8),
  (4465, 0x8d05a00af045412211cd17e0f061dc278628022e6)] = true := by
  decide +kernel

private theorem c6_86 : run g6 6 cl6 4475 [(4475, 0x8d05970ae044d12211be17e0ef81dc277428022d4),
  (4485, 0x8d058e0ae044512111b017e0eea1db276227f22c3),
  (4495, 0x8d05850ad043e12111a117c0edd1db275027f22b1),
  (4505, 0x8c057d0ac0437120119317c0ecf1db273e27f229f),
  (4515, 0x8c05740ac042f121118417c0ec11da272c27e228e),
  (4525, 0x8b056c0ab0428120117617b0eb41db271927f227c)] = true := by
  decide +kernel

private theorem c6_87 : run g6 6 cl6 4535 [(4535, 0x8b05630aa0421120116717b0ea61db270727e226b),
  (4545, 0x8a055b0a9041a120115917a0e991db26f527e2259),
  (4555, 0x8a05520a9041211f114b17a0e8b1da26e327d2248),
  (4565, 0x89054a0a8040b11f113c1790e7e1da26d127d2236),
  (4575, 0x8805420a7040411f112e1790e701da26bf27c2225),
  (4585, 0x8905390a703fd11e11201780e631da26ad27d2213)] = true := by
  decide +kernel

private theorem c6_88 : run g6 6 cl6 4595 [(4595, 0x8805310a603f611d11121780e551da269b27c2202),
  (4605, 0x8705290a503ef11e11031780e481d9268927c21f0),
  (4615, 0x8705210a503e811d10f51770e3b1d9267727b21df),
  (4625, 0x8605190a303e211d10e71770e2d1d9266527b21ce),
  (4635, 0x8505110a303db11c10d91760e201d8265427b21bc),
  (4645, 0x8605080a203d411c10cb1760e131d8264227a21ab)] = true := by
  decide +kernel

private theorem c6_89 : run g6 6 cl6 4655 [(4655, 0x8505000a203cd11c10bd1750e061d8263027b2199),
  (4665, 0x8504f80a103c611c10ae1740df91d8261e27a2188),
  (4675, 0x8404f10a003c011c10a01740deb1d8260c27a2177),
  (4685, 0x8304e90a003b911b10921740dde1d825fa2792166),
  (4695, 0x8304e109e03b311b10841730dd11d825e82792154),
  (4705, 0x8304d909e03ac11b10761730dc41d725d72792143)] = true := by
  decide +kernel

private theorem c6_90 : run g6 6 cl6 4715 [(4715, 0x8204d109e03a511a10691720db71d725c52782132),
  (4725, 0x8104ca09d039f119105b1720daa1d725b32782121),
  (4735, 0x8104c209c0399119104d1710d9d1d725a1278210f),
  (4745, 0x8104ba09c0392119103f1710d901d6259027820fe),
  (4755, 0x8004b309b038c11910311700d831d6257e27720ed),
  (4765, 0x8004ab09b038511910231700d761d6256c27720dc)] = true := by
  decide +kernel

private theorem c6_91 : run g6 6 cl6 4775 [(4775, 0x8004a309a037f11810161700d691d6255a27620cb),
  (4785, 0x7f049c0990379118100816e0d5d1d5254927620ba),
  (4795, 0x7e049509803731180ffa16e0d501d6253727620a9),
  (4805, 0x7e048d097036d1180fec16e0d431d525262752098),
  (4815, 0x7d048609703661170fdf16d0d361d525142762086),
  (4825, 0x7d047e09603601170fd116c0d2a1d525022762075)] = true := by
  decide +kernel

private theorem c6_92 : run g6 6 cl6 4835 [(4835, 0x7c0477096035a1170fc316c0d1d1d424f12752064),
  (4845, 0x7c047009503541160fb616c0d101d524df2752053),
  (4855, 0x7b0469094034e1160fa816b0d041d424ce2752042),
  (4865, 0x7b046109403481150f9b16b0cf71d424bc2742031),
  (4875, 0x7b045a09203431150f8d1690ceb1d324ab2732021),
  (4885, 0x7a0453091033d1140f801690cde1d424992732010)] = true := by
  decide +kernel

private theorem c6_93 : run g6 6 cl6 4895 [(4895, 0x7a044c09103371150f721680cd21d324882731fff),
  (4905, 0x79044509103311140f651680cc51d324762721fee),
  (4915, 0x79043e090032b1130f581670cb91d324652721fdd),
  (4925, 0x78043708f03261130f4a1670cac1d324532721fcc),
  (4935, 0x78043008e03201130f3d1670ca01d224422721fbb),
  (4945, 0x77042908e031a1120f301660c941d324302721faa)] = true := by
  decide +kernel

private theorem c6_94 : run g6 6 cl6 4955 [(4955, 0x77042208d03151120f221660c871d2241f2711f9a),
  (4965, 0x76041c08c030f1120f151650c7b1d2240e2701f89),
  (4975, 0x76041508b030a1110f081640c6f1d223fc2701f78),
  (4985, 0x75040e08b03041110efb1640c621d123eb2701f67),
  (4995, 0x75040708a02ff1100eee1640c561d123da26f1f57),
  (5005, 0x74040108a02f91110ee01630c4a1d123c826f1f46)] = true := by
  decide +kernel

private theorem c6_95 : run g6 6 cl6 5015 [(5015, 0x7403fa08902f41100ed31620c3e1d123b726f1f35),
  (5025, 0x7303f408902ee1100ec61620c321d023a626e1f25),
  (5035, 0x7303ed08802e910f0eb91610c261d0239526e1f14),
  (5045, 0x7203e708702e410f0eac1600c1a1d1238326e1f03),
  (5055, 0x7203e008602df10f0e9f1600c0e1d0237226d1ef3),
  (5065, 0x7103da08602d910e0e9215f0c021d0236126d1ee2)] = true := by
  decide +kernel

private theorem c6_96 : run g6 6 cl6 5075 [(5075, 0x7103d308502d410e0e8515f0bf61cf235026d1ed1),
  (5085, 0x7003cd08402cf10e0e7815e0bea1cf233f26c1ec1),
  (5095, 0x6f03c708402ca10e0e6b15e0bde1d0232d26d1eb0),
  (5105, 0x7003c008302c510c0e5f15d0bd21cf231c26c1ea0),
  (5115, 0x6f03ba08202c010c0e5215d0bc61cf230b26c1e8f),
  (5125, 0x6e03b408202bb10c0e4515d0bba1cf22fa26b1e7f)] = true := by
  decide +kernel

private theorem c6_97 : run g6 6 cl6 5135 [(5135, 0x6e03ae08102b610c0e3815b0baf1ce22e926b1e6e),
  (5145, 0x6e03a708002b110c0e2b15b0ba31ce22d826a1e5e),
  (5155, 0x6d03a108002ac10b0e1f15b0b971ce22c726a1e4e),
  (5165, 0x6d039b07f02a710b0e121590b8c1cd22b626a1e3d),
  (5175, 0x6c039507f02a210b0e051590b801cd22a52691e2d),
  (5185, 0x6c038f07e029d10a0df91590b741cd22942691e1c)] = true := by
  decide +kernel

private theorem c6_98 : run g6 6 cl6 5195 [(5195, 0x6b038907d029910a0dec1580b691cd22832691e0c),
  (5205, 0x6b038307c029410a0ddf1580b5d1cd22722681dfc),
  (5215, 0x6b037d07c028f1090dd31570b521cc22612681deb),
  (5225, 0x69037807c028a1090dc61570b461cc22502681ddb),
  (5235, 0x69037207a02861080dba1560b3b1cc223f2671dcb),
  (5245, 0x69036c07a02811080dad1560b2f1cc222e2671dba),
  (5255, 0x690366079027d1070da11550b241cc221d2671daa)] = true := by
  decide +kernel

private theorem c6_99 : run g6 6 cl6 5265 [(5265, 0x68036007902781070d941550b181cb220d2661d9a),
  (5275, 0x67035b07902731070d881540b0d1cb21fc2661d8a),
  (5285, 0x670355078026f1060d7c1530b021cb21eb2651d7a),
  (5295, 0x67034f076026b1060d6f1530af61cb21da2661d69),
  (5305, 0x66034a07602661060d631520aeb1cb21c92651d59),
  (5315, 0x66034407502621050d571510ae01cb21b82651d49),
  (5325, 0x65033f075025d1040d4b1500ad51ca21a82641d39)] = true := by
  decide +kernel

private theorem c6_100 : run g6 6 cl6 5335 [(5335, 0x65033907402591050d3e1500aca1ca21972641d29),
  (5345, 0x64033407302551040d321500abe1ca21862631d19),
  (5355, 0x64032e07402501040d2614f0ab31c921762631d09),
  (5365, 0x630329073024c1030d1a14f0aa81c921652621cf9),
  (5375, 0x62032407202481030d0e14e0a9d1c921542621ce9),
  (5385, 0x63031e07102441020d0214d0a921c821442621cd9),
  (5395, 0x62031907002401020cf614d0a871c821332611cc9)] = true := by
  decide +kernel

private theorem c6_101 : run g6 6 cl6 5405 [(5405, 0x610314071023b1010cea14c0a7c1c821222611cb9),
  (5415, 0x62030e07002371010cde14c0a711c821122611ca9),
  (5425, 0x61030906f02331010cd214b0a661c821012601c99),
  (5435, 0x60030406f022f1000cc614a0a5c1c820f02601c89),
  (5445, 0x6002ff06e022b1000cba1490a511c720e02601c79),
  (5455, 0x5f02fa06d02271000cae1490a461c720cf2601c69),
  (5465, 0x5f02f506d02230ff0ca21480a3b1c720bf25f1c59)] = true := by
  decide +kernel

private theorem c6_102 : run g6 6 cl6 5475 [(5475, 0x5e02f006c021f0ff0c961480a301c720ae25f1c49),
  (5485, 0x5e02eb06c021b0ff0c8a1470a261c6209e25e1c3a),
  (5495, 0x5d02e606a02180fe0c7f1470a1b1c6208d25e1c2a),
  (5505, 0x5d02e106a02140fe0c731460a101c6207d25e1c1a),
  (5515, 0x5c02dc06902100fe0c671450a061c5206d25d1c0a),
  (5525, 0x5c02d7069020c0fd0c5c14509fb1c5205c25d1bfa),
  (5535, 0x5c02d206902080fc0c5014409f11c5204c25c1beb)] = true := by
  decide +kernel

private theorem c6_103 : run g6 6 cl6 5545 [(5545, 0x5c02cd06702050fc0c4414409e61c5203b25c1bdb),
  (5555, 0x5a02c906702010fb0c3914209dc1c5202b25c1bcb),
  (5565, 0x5a02c406701fd0fb0c2d14209d11c4201b25b1bbc),
  (5575, 0x5a02bf06701f90fb0c2214109c71c4200a25b1bac),
  (5585, 0x5a02ba06501f60fb0c1614109bc1c41ffa25b1b9c),
  (5595, 0x5902b606501f20fa0c0b14009b21c31fea25a1b8d),
  (5605, 0x5902b106401ef0fa0bff13f09a81c41fd925a1b7d)] = true := by
  decide +kernel

private theorem c6_104 : run g6 6 cl6 5615 [(5615, 0x5902ac06401eb0f90bf413f099d1c31fc92591b6e),
  (5625, 0x5802a806301e80f90be813e09931c31fb92591b5e),
  (5635, 0x5802a306301e40f80bdd13e09891c21fa92581b4f),
  (5645, 0x57029f06201e10f80bd213d097f1c31f982581b3f),
  (5655, 0x57029a06201dd0f80bc613d09741c21f882571b30),
  (5665, 0x56029606101da0f70bbb13c096a1c21f782571b20),
  (5675, 0x56029106101d60f70bb013b09601c21f682571b11)] = true := by
  decide +kernel

private theorem c6_105 : run g6 6 cl6 5685 [(5685, 0x55028d06001d30f70ba413b09561c11f582571b01),
  (5695, 0x54028905f01d00f60b9913a094c1c11f482561af2),
  (5705, 0x55028405f01cc0f60b8e13909421c01f382561ae2),
  (5715, 0x54028005e01c90f50b8313909381c01f282551ad3),
  (5725, 0x53027c05d01c60f50b78138092e1c11f172551ac4),
  (5735, 0x53027705e01c20f40b6d13709241c01f072551ab4),
  (5745, 0x53027305d01bf0f40b62137091a1c01ef72541aa5)] = true := by
  decide +kernel

private theorem c6_106 : run g6 6 cl6 5755 [(5755, 0x52026f05c01bc0f30b5713609101c01ee72531a96),
  (5765, 0x52026b05b01b90f30b4c13609061c01ed72541a86),
  (5775, 0x51026705b01b60f20b4113508fc1bf1ec72531a77),
  (5785, 0x50026305a01b30f20b3613408f31bf1eb72521a68),
  (5795, 0x51025e05a01af0f20b2b13308e91bf1ea72531a58),
  (5805, 0x50025a05a01ac0f10b2013308df1bf1e972521a49),
  (5815, 0x50025605901a90f10b1513308d51be1e882521a3a)] = true := by
  decide +kernel

private theorem c6_107 : run g6 6 cl6 5825 [(5825, 0x50025205901a60f10b0a13108cc1bd1e782511a2b),
  (5835, 0x4f024e05801a30f10aff13108c21bd1e682501a1c),
  (5845, 0x4f024a05801a00ef0af513108b81bd1e582501a0d),
  (5855, 0x4e0246057019d0ef0aea13008af1bd1e4825019fd),
  (5865, 0x4e0242057019a0ef0adf12f08a51bd1e3825019ee),
  (5875, 0x4d023f05601970ef0ad412e089c1bd1e2824f19df),
  (5885, 0x4d023b05601940ee0aca12e08921bc1e1924f19d0)] = true := by
  decide +kernel

private theorem c6_108 : run g6 6 cl6 5895 [(5895, 0x4c023705401920ee0abf12d08891bc1e0924e19c1),
  (5905, 0x4c0233054018f0ed0ab512d087f1bc1df924e19b2),
  (5915, 0x4c022f054018c0ed0aaa12c08761bc1de924e19a3),
  (5925, 0x4b022c05301890ed0a9f12b086d1bb1dda24d1994),
  (5935, 0x4b022805301860ec0a9512b08631bb1dca24d1985),
  (5945, 0x4b022405301830ec0a8a12a085a1bb1dba24c1976),
  (5955, 0x4a022005201810eb0a8012908511ba1dab24c1967)] = true := by
  decide +kernel

private theorem c6_109 : run g6 6 cl6 5965 [(5965, 0x49021d051017e0eb0a7512908471ba1d9b24c1958),
  (5975, 0x490219051017b0ea0a6b128083e1ba1d8b24a194a),
  (5985, 0x48021605101780ea0a6112708351b91d7c24a193b),
  (5995, 0x48021205001760ea0a56126082c1b91d6c24a192c),
  (6005, 0x49020e05001730e90a4c12608231b91d5d24a191d),
  (6015, 0x48020b05001700e80a42125081a1b91d4d249190e),
  (6025, 0x48020704f016e0e90a3712408111b91d3d24918ff)] = true := by
  decide +kernel

private theorem c6_110 : run g6 6 cl6 6035 [(6035, 0x47020404e016b0e80a2d12408071b81d2e24818f1),
  (6045, 0x47020004d01690e70a2312407fe1b81d1e24818e2),
  (6055, 0x4601fd04d01660e70a1912307f51b81d0f24818d3),
  (6065, 0x4501fa04c01640e60a0f12107ed1b81cff24818c4),
  (6075, 0x4601f604c01610e60a0512107e41b71cf024618b6),
  (6085, 0x4501f304b015f0e609fa12007db1b61ce124618a7),
  (6095, 0x4501ef04c015c0e609f012007d21b71cd12461898)] = true := by
  decide +kernel

private theorem c6_111 : run g6 6 cl6 6105 [(6105, 0x4401ec04b015a0e509e611f07c91b61cc2245188a),
  (6115, 0x4401e904b01570e509dc11f07c01b61cb2245187b),
  (6125, 0x4301e604a01550e409d211e07b71b61ca3245186c),
  (6135, 0x4401e204a01520e409c811d07af1b51c94244185e),
  (6145, 0x4301df04901500e209bf11d07a61b61c84244184f),
  (6155, 0x4201dc048014e0e209b511c079d1b51c752431841),
  (6165, 0x4201d9049014b0e209ab11b07951b41c662431832)] = true := by
  decide +kernel

private theorem c6_112 : run g6 6 cl6 6175 [(6175, 0x4201d504801490e209a111b078c1b51c562421824),
  (6185, 0x4201d204701470e1099711a07831b41c472421815),
  (6195, 0x4101cf04701440e1098d119077b1b41c382411807),
  (6205, 0x4101cc04701420e0098411907721b31c2924117f8),
  (6215, 0x4001c904601400e0097a118076a1b41c1924117ea),
  (6225, 0x4001c6046013d0e0097011807611b31c0a24017dc),
  (6235, 0x4001c3046013b0df096611607591b31bfb24017cd)] = true := by
  decide +kernel

private theorem c6_113 : run g6 6 cl6 6245 [(6245, 0x3f01c004501390de095d11607501b21bec23f17bf),
  (6255, 0x3f01bd04401370de095311507481b21bdd23f17b0),
  (6265, 0x3f01ba04401350dd094a11407401b21bce23f17a2),
  (6275, 0x3e01b704401320dd094011407371b11bbf23e1794),
  (6285, 0x3e01b404401300dc0937113072f1b21baf23d1786),
  (6295, 0x3e01b1043012e0dc092d11207271b11ba023d1777),
  (6305, 0x3e01ae043012c0db0924111071f1b11b9123d1769),
  (6315, 0x3d01ab042012a0db091a11107161b11b8223c175b)] = true := by
  decide +kernel

private theorem c6_114 : run g6 6 cl6 6325 [(6325, 0x3c01a904201280db0911111070e1b11b7323b174d),
  (6335, 0x3c01a604101260db090711007061b01b6423c173e),
  (6345, 0x3c01a304101240da08fe10f06fe1b01b5523b1730),
  (6355, 0x3c01a004001220d908f510e06f61b01b4623a1722),
  (6365, 0x3c019d04001200d908eb10d06ee1b01b3723a1714),
  (6375, 0x3a019b03f011e0d908e210d06e61ae1b292391706),
  (6385, 0x3a019803f011c0d808d910c06de1ae1b1a23916f8),
  (6395, 0x3a019503f011a0d708d010b06d61ae1b0b23816ea)] = true := by
  decide +kernel

private theorem c6_115 : run g6 6 cl6 6405 [(6405, 0x3a019203e01180d808c610b06ce1ae1afc23816dc),
  (6415, 0x39019003e01160d708bd10a06c61ae1aed23716ce),
  (6425, 0x39018d03e01140d608b410906be1ae1ade23716c0),
  (6435, 0x39018a03d01120d608ab10906b61ad1acf23616b2),
  (6445, 0x38018803d01100d508a210806ae1ac1ac123616a4),
  (6455, 0x39018503d010e0d5089910706a71ac1ab22351696),
  (6465, 0x38018303d010c0d40890106069f1ac1aa32351688),
  (6475, 0x38018003c010a0d4088710606971ac1a94235167a)] = true := by
  decide +kernel

private theorem c6_116 : run g6 6 cl6 6485 [(6485, 0x37017e03b01090d4087e106068f1ab1a86234166c),
  (6495, 0x37017b03b01070d3087510406881ab1a77234165e),
  (6505, 0x37017803b01050d3086c10406801ab1a682341650),
  (6515, 0x36017603b01030d2086310406781aa1a5a2331642),
  (6525, 0x37017303a01010d2085a10206711aa1a4b2331634),
  (6535, 0x36017103901000d1085210206691aa1a3c2321627),
  (6545, 0x35016f03900fe0d1084910106621a91a2e2321619),
  (6555, 0x35016c03900fc0d00840101065a1a91a1f231160b)] = true := by
  decide +kernel

private theorem c6_117 : run g6 6 cl6 6565 [(6565, 0x35016a03900fa0d008370ff06531aa1a1023115fd),
  (6575, 0x35016703800f90cf082f0ff064b1a91a0223015f0),
  (6585, 0x34016503800f70cf08260fe06441a919f323015e2),
  (6595, 0x34016303800f50cf081d0fe063c1a819e523015d4),
  (6605, 0x34016003800f30ce08150fd06351a819d622e15c7),
  (6615, 0x33015e03700f20cd080c0fc062e1a719c822e15b9),
  (6625, 0x33015c03700f00cd08030fc06261a819b922e15ab),
  (6635, 0x33015903700ee0cc07fb0fb061f1a719ab22d159e)] = true := by
  decide +kernel

private theorem c6_118 : run g6 6 cl6 6645 [(6645, 0x33015703600ed0cc07f20fa06181a7199c22d1590),
  (6655, 0x32015503600eb0cb07ea0fa06101a6198e22c1583),
  (6665, 0x32015303500ea0cc07e10f906091a6198022c1575),
  (6675, 0x32015003500e80cb07d90f806021a6197122b1568),
  (6685, 0x32014e03500e60ca07d10f705fb1a5196322b155a),
  (6695, 0x31014c03400e50ca07c80f705f41a5195522a154d),
  (6705, 0x31014a03400e30c907c00f605ed1a5194622a153f),
  (6715, 0x30014803300e20c807b80f505e61a519382291532)] = true := by
  decide +kernel

private theorem c6_119 : run g6 6 cl6 6725 [(6725, 0x31014503400e00c907af0f405df1a4192a2291524),
  (6735, 0x30014303300df0c807a70f405d81a4191b2281517),
  (6745, 0x30014103300dd0c7079f0f305d11a4190d228150a),
  (6755, 0x30013f03200dc0c607970f205ca1a318ff22814fc),
  (6765, 0x2f013d03200da0c7078e0f205c31a318f122714ef),
  (6775, 0x2f013b03200d90c607860f105bc1a218e322614e2),
  (6785, 0x2f013903200d70c5077e0f105b51a318d422614d4),
  (6795, 0x2e013703100d60c507760f005ae1a218c622514c7)] = true := by
  decide +kernel

private theorem c6_120 : run g6 6 cl6 6805 [(6805, 0x2e013503100d40c4076e0ef05a71a218b822514ba),
  (6815, 0x2e013303100d30c407660ef05a01a118aa22514ac),
  (6825, 0x2d013103100d10c3075e0ee059a1a1189c224149f),
  (6835, 0x2d012f03000d00c307560ed05931a1188e2241492),
  (6845, 0x2d012d02f00cf0c2074e0ed058c1a018802231485),
  (6855, 0x2d012b03000cd0c207460eb05861a018722221478),
  (6865, 0x2d012902f00cc0c2073e0eb057f19f1864222146b),
  (6875, 0x2c012702e00cb0c107360eb057819f1856222145d)] = true := by
  decide +kernel

private theorem c6_121 : run g6 6 cl6 6885 [(6885, 0x2c012502f00c90c1072e0e9057219f18482211450),
  (6895, 0x2c012302e00c80c107260e9056b19e183a2211443),
  (6905, 0x2c012102f00c60bf071f0e8056519e182c2201436),
  (6915, 0x2c011f02e00c50bf07170e8055e19e181e2201429),
  (6925, 0x2b011e02d00c40bf070f0e6055819e181021f141c),
  (6935, 0x2b011c02e00c20bf07070e6055119d180221f140f),
  (6945, 0x2a011a02d00c10bd07000e5054b19d17f421e1402),
  (6955, 0x2a011802d00c00bd06f80e5054419d17e621e13f5)] = true := by
  decide +kernel

private theorem c6_122 : run g6 6 cl6 6965 [(6965, 0x2a011602c00bf0bd06f00e4053e19d17d821d13e8),
  (6975, 0x2a011402c00bd0bc06e90e3053819d17ca21d13db),
  (6985, 0x29011302c00bc0bc06e10e3053119c17bd21c13ce),
  (6995, 0x29011102b00bb0bb06da0e2052b19c17af21b13c2),
  (7005, 0x29010f02b00ba0bb06d20e1052519b17a121b13b5),
  (7015, 0x29010d02b00b80bb06ca0e1051e19b179321a13a8),
  (7025, 0x28010c02b00b70ba06c30e0051819a178621a139b),
  (7035, 0x28010a02a00b60b906bc0df051219a177821a138e)] = true := by
  decide +kernel

private theorem c6_123 : run g6 6 cl6 7045 [(7045, 0x28010802a00b50b906b40de050c19a176a2191381),
  (7055, 0x28010602a00b40b806ad0dd050619a175c2181375),
  (7065, 0x28010502a00b20b806a50de04ff199174f2181368),
  (7075, 0x28010302a00b10b8069e0dd04f91991741218135b),
  (7085, 0x28010102900b00b706970dc04f31981734216134f),
  (7095, 0x27010002900af0b7068f0db04ed19817262161342),
  (7105, 0x2700fe02800ae0b606880db04e719817182161335),
  (7115, 0x2600fd02800ad0b606810da04e1197170b2151329),
  (7125, 0x2600fb02900ab0b5067a0d904db19816fd215131c)] = true := by
  decide +kernel

private theorem c6_124 : run g6 6 cl6 7135 [(7135, 0x2700f902800aa0b506720d904d519716f0215130f),
  (7145, 0x2600f802800a90b5066b0d804cf19716e22141303),
  (7155, 0x2600f602800a80b406640d804c919616d521312f6),
  (7165, 0x2500f502700a70b3065d0d604c419616c721212ea),
  (7175, 0x2500f302700a60b306560d504be19516ba21212dd),
  (7185, 0x2600f102700a50b2064f0d504b819616ac21112d1),
  (7195, 0x2500f002600a40b206480d404b2195169f21112c4),
  (7205, 0x2500ee02600a30b106410d404ac194169221012b8),
  (7215, 0x2400ed02600a20b1063a0d304a7194168421012ab)] = true := by
  decide +kernel

private theorem c6_125 : run g6 6 cl6 7225 [(7225, 0x2500eb02600a00b006330d204a1194167720f129f),
  (7235, 0x2400ea026009f0b0062c0d2049b194166920f1293),
  (7245, 0x2400e8026009e0af06250d10496193165c20f1286),
  (7255, 0x2400e7026009d0af061e0d00490193164f20e127a),
  (7265, 0x2400e5025009c0af06170d0048a192164220d126e),
  (7275, 0x2300e4025009b0ae06100cf0485193163420d1261),
  (7285, 0x2300e3025009a0ad060a0ce047f192162720c1255),
  (7295, 0x2300e102500990ad06030cd047a191161a20b1249),
  (7305, 0x2200e002400980ad05fc0cd0474191160d20c123c)] = true := by
  decide +kernel

private theorem c6_126 : run g6 6 cl6 7315 [(7315, 0x2300de02400970ac05f50cc046f19115ff20b1230),
  (7325, 0x2200dd02400960ab05ef0cc046919115f220a1224),
  (7335, 0x2200dc02400950ab05e80cb046419015e52091218),
  (7345, 0x2200da02400940ab05e10ca045e19015d8209120c),
  (7355, 0x2100d902300930aa05db0c9045918f15cb2081200),
  (7365, 0x2200d702200930aa05d40c9045318f15be20811f3),
  (7375, 0x2100d602200920a905ce0c8044e18e15b120811e7),
  (7385, 0x2100d502200910a905c70c7044918e15a420711db),
  (7395, 0x2100d302200900a905c00c7044318e159720611cf)] = true := by
  decide +kernel

private theorem c6_127 : run g6 6 cl6 7405 [(7405, 0x2100d2022008f0a805ba0c6043e18e158920611c3),
  (7415, 0x2000d1022008e0a805b30c5043918e157c20511b7),
  (7425, 0x2100cf022008d0a705ad0c5043418e156f20511ab),
  (7435, 0x2000ce021008c0a605a70c5042e18c1563204119f),
  (7445, 0x2000cd021008b0a605a00c4042918c15562041193),
  (7455, 0x1f00cc021008a0a5059a0c3042418c15492031187),
  (7465, 0x2000ca02100890a505930c2041f18b153c203117b),
  (7475, 0x1f00c902000890a5058d0c1041a18b152f202116f),
  (7485, 0x1f00c802000880a405870c1041518b15222011164)] = true := by
  decide +kernel

private theorem c6_128 : run g6 6 cl6 7495 [(7495, 0x1f00c702000870a305810c0041018b15152001158),
  (7505, 0x1f00c502000860a3057a0bf040b18a1508200114c),
  (7515, 0x1f00c402000850a305740bf040618a14fb2001140),
  (7525, 0x1e00c302000840a2056e0be040118914ef1ff1134),
  (7535, 0x1e00c202000830a105680bd03fc18914e21fe1129),
  (7545, 0x1f00c001f00830a205610bd03f718914d51fe111d),
  (7555, 0x1e00bf01f00820a1055b0bc03f218914c81fd1111),
  (7565, 0x1e00be01f00810a005550bc03ed18814bc1fd1105),
  (7575, 0x1e00bd01f00800a0054f0bb03e818814af1fc10fa)] = true := by
  decide +kernel

private theorem c6_129 : run g6 6 cl6 7585 [(7585, 0x1d00bc01f007f09f05490ba03e318814a21fb10ee),
  (7595, 0x1d00bb01f007e09f05430ba03de18714961fb10e2),
  (7605, 0x1e00b901e007e09e053d0ba03d918714891fa10d7),
  (7615, 0x1d00b801e007d09e05370b803d5187147c1fa10cb),
  (7625, 0x1d00b701e007c09d05310b803d018614701fa10bf),
  (7635, 0x1d00b601e007b09d052b0b703cb18614631f910b4),
  (7645, 0x1c00b501d007b09d05250b703c618514571f810a8),
  (7655, 0x1c00b401d007a09c051f0b603c2185144a1f7109d),
  (7665, 0x1c00b301d007909c05190b503bd185143d1f71091)] = true := by
  decide +kernel

private theorem c6_130 : run g6 6 cl6 7675 [(7675, 0x1c00b201d007809b05140b503b818414311f61086),
  (7685, 0x1b00b101c007809a050e0b403b418414241f6107a),
  (7695, 0x1c00af01c007709a05080b303af18314181f5106f),
  (7705, 0x1c00ae01c007609a05020b303aa182140c1f41064),
  (7715, 0x1c00ad01d007509a04fc0b203a618313ff1f41058),
  (7725, 0x1b00ac01c007509804f70b203a118213f31f3104d),
  (7735, 0x1b00ab01c007409804f10b1039d18213e61f31041),
  (7745, 0x1b00aa01c007309804eb0b0039818113da1f21036),
  (7755, 0x1b00a901c007209704e60af039418113ce1f1102b),
  (7765, 0x1b00a801b007209704e00af038f18113c11f2101f)] = true := by
  decide +kernel

private theorem c6_131 : run g6 6 cl6 7775 [(7775, 0x1b00a701b007109704da0ae038b18013b51f11014),
  (7785, 0x1a00a601b007009604d50ae038617f13a91f01009),
  (7795, 0x1a00a501b007009604cf0ad0382180139c1ef0ffe),
  (7805, 0x1a00a401b006f09504ca0ac037e17f13901ef0ff2),
  (7815, 0x1a00a301b006e09504c40ac037917f13841ee0fe7),
  (7825, 0x1a00a201a006e09404bf0ab037517e13781ee0fdc),
  (7835, 0x1a00a101a006d09404b90ab037017e136b1ed0fd1),
  (7845, 0x1a00a001a006c09304b40aa036c17e135f1ec0fc6),
  (7855, 0x19009f01a006c09304ae0a9036817d13531ec0fbb),
  (7865, 0x19009e01a006b09204a90a8036417d13471eb0fb0)] = true := by
  decide +kernel

private theorem c6_132 : run g6 6 cl6 7875 [(7875, 0x19009d01a006a09104a40a9035f17c133b1ea0fa5),
  (7885, 0x19009c019006a091049e0a8035b17c132f1eb0f99),
  (7895, 0x19009b019006909104990a7035717b13231ea0f8e),
  (7905, 0x19009a01a006809104930a6035317c13161e90f83),
  (7915, 0x18009a0190068090048e0a5034f17b130a1e90f78),
  (7925, 0x180099019006708f04890a6034a17b12fe1e80f6d),
  (7935, 0x180098019006608f04840a5034617b12f21e70f63),
  (7945, 0x180097018006608f047e0a4034217a12e61e60f58),
  (7955, 0x180096019006508e04790a3033e17a12da1e60f4d),
  (7965, 0x180095018006508e04740a3033a17912ce1e50f42)] = true := by
  decide +kernel

private theorem c6_133 : run g6 6 cl6 7975 [(7975, 0x180094018006408d046f0a2033617912c21e50f37),
  (7985, 0x180093018006308c046a0a1033217812b71e40f2c),
  (7995, 0x180092018006308c04650a1032e17712ab1e40f21),
  (8005, 0x180091018006208c045f0a0032a177129f1e30f16),
  (8015, 0x170091017006208c045a0a0032617712931e20f0c),
  (8025, 0x170090017006108b045509f032217712871e20f01),
  (8035, 0x17008f018006008b045009f031e177127b1e10ef6),
  (8045, 0x17008e017006008a044b09e031a176126f1e10eeb),
  (8055, 0x17008d017005f08a044609e031617512641e00ee1),
  (8065, 0x17008c017005f089044109d031217512581df0ed6)] = true := by
  decide +kernel

private theorem c6_134 : run g6 6 cl6 8075 [(8075, 0x16008c017005e089043c09c030f175124c1df0ecb),
  (8085, 0x16008b017005d089043709b030b17512401de0ec1),
  (8095, 0x16008a017005d087043309b030717412351de0eb6),
  (8105, 0x160089017005c087042e09b030317412291dc0eac),
  (8115, 0x160088016005c087042909a02ff173121d1dc0ea1),
  (8125, 0x160087016005b086042409902fc17212121dc0e96),
  (8135, 0x150087016005b086041f09902f817212061db0e8c),
  (8145, 0x150086016005a086041a09802f417211fa1db0e81),
  (8155, 0x150085015005a085041609802f017111ef1da0e77),
  (8165, 0x1600840160059084041109702ed17111e31da0e6c)] = true := by
  decide +kernel

private theorem c6_135 : run g6 6 cl6 8175 [(8175, 0x1500840150059084040c09602e917011d81d80e62),
  (8185, 0x1500830160058084040709602e517111cc1d70e58),
  (8195, 0x1500820150058083040309502e217011c11d70e4d),
  (8205, 0x150081015005708303fe09502de17011b51d60e43),
  (8215, 0x150080016005608303f909402db16f11aa1d60e38),
  (8225, 0x140080015005608203f509402d716f119e1d50e2e),
  (8235, 0x14007f015005508203f009302d316e11931d50e24),
  (8245, 0x15007e015005508203eb09202d016e11871d50e19),
  (8255, 0x15007d015005408103e709202cc16e117c1d40e0f),
  (8265, 0x14007d014005408103e209102c916d11711d30e05)] = true := by
  decide +kernel

private theorem c6_136 : run g6 6 cl6 8275 [(8275, 0x14007c015005308003de09102c516d11651d20dfb),
  (8285, 0x14007b014005308003d909002c216c115a1d20df0),
  (8295, 0x13007b015005207f03d509002be16b114f1d10de6),
  (8305, 0x14007a014005207f03d008f02bb16c11431d00ddc),
  (8315, 0x140079013005207e03cc08e02b816b11381d00dd2),
  (8325, 0x140078014005107e03c708e02b416a112d1cf0dc8),
  (8335, 0x130078013005107d03c308d02b116b11211ce0dbe),
  (8345, 0x130077014005007c03bf08d02ad16a11161cd0db4),
  (8355, 0x140076013005007d03ba08c02aa16a110b1cd0daa),
  (8365, 0x130076014004f07c03b608b02a716911001cd0d9f),
  (8375, 0x130075013004f07c03b108c02a316810f51cc0d95)] = true := by
  decide +kernel

private theorem c6_137 : run g6 6 cl6 8385 [(8385, 0x130074013004e07b03ad08b02a016810ea1cc0d8b),
  (8395, 0x120074013004e07b03a908a029d16810de1cb0d81),
  (8405, 0x130073013004d07a03a5089029a16810d31ca0d77),
  (8415, 0x130072013004d07a03a0089029616710c81c90d6e),
  (8425, 0x120072013004c07a039c089029316710bd1c80d64),
  (8435, 0x120071013004c0790398088029016610b21c80d5a),
  (8445, 0x130070012004c0780394087028d16610a71c70d50),
  (8455, 0x120070013004b079038f0870289165109c1c70d46),
  (8465, 0x12006f012004b078038b087028616510911c60d3c),
  (8475, 0x11006f012004a0770387086028316510861c60d32),
  (8485, 0x12006e012004a07703830850280164107b1c50d28)] = true := by
  decide +kernel

private theorem c6_138 : run g6 6 cl6 8495 [(8495, 0x12006d0120049076037f085027d16410701c40d1f),
  (8505, 0x11006d0120049076037b084027a16410651c30d15),
  (8515, 0x12006c011004907503770830277163105a1c30d0b),
  (8525, 0x12006b01200480750373083027416210501c30d01),
  (8535, 0x11006b0110048074036f082027116210451c10cf8),
  (8545, 0x11006a0120047074036b083026d161103a1c10cee),
  (8555, 0x11006a01100470740367082026a161102f1c10ce4),
  (8565, 0x11006901200460730363082026716110241bf0cdb),
  (8575, 0x1100680110046073035f081026416110191bf0cd1),
  (8585, 0x1100680110046073035b0810261160100f1be0cc8),
  (8595, 0x11006701100450720357080025e15f10041be0cbe)] = true := by
  decide +kernel

private theorem c6_139 : run g6 6 cl6 8605 [(8605, 0x10006701100450720353080025b15f0ff91be0cb4),
  (8615, 0x1100660110044072034f07e025915f0fee1bc0cab),
  (8625, 0x1100650110044071034b07e025615e0fe41bc0ca1),
  (8635, 0x1000650100044071034707d025315e0fd91bb0c98),
  (8645, 0x1100640110043071034307d025015e0fce1bb0c8e),
  (8655, 0x1000640100043071033f07d024d15d0fc41ba0c85),
  (8665, 0x100063010004306f033c07c024a15d0fb91ba0c7b),
  (8675, 0x100063010004206f033807c024715c0faf1b90c72),
  (8685, 0x100062010004206f033407b024415c0fa41b80c69),
  (8695, 0xf0062011004106f033007a024215b0f9a1b80c5f),
  (8705, 0x100061010004106e032d07a023f15b0f8f1b70c56)] = true := by
  decide +kernel

private theorem c6_140 : run g6 6 cl6 8715 [(8715, 0x100060010004106e032907a023c15a0f851b60c4d),
  (8725, 0x100060010004006d0325079023915a0f7a1b60c43),
  (8735, 0x10005f010004006d032107902361590f701b50c3a),
  (8745, 0xf005f00f004006c031e07802341590f651b40c31),
  (8755, 0x10005e010003f06c031a07802311580f5b1b40c27),
  (8765, 0xf005e00f003f06b0317077022e1590f501b30c1e),
  (8775, 0xf005d00f003f06b0313077022b1580f461b20c15),
  (8785, 0xf005d010003e06b030f07602291570f3c1b10c0c),
  (8795, 0xf005c00f003e06a030c07602261570f311b00c03),
  (8805, 0xf005c010003d06a030807602231560f271b00bfa),
  (8815, 0xf005b00f003d069030507502211560f1d1b00bf0)] = true := by
  decide +kernel

private theorem c6_141 : run g6 6 cl6 8825 [(8825, 0xf005b00f003d0690301074021e1560f121af0be7),
  (8835, 0xf005a00f003c06902fe074021b1550f081ae0bde),
  (8845, 0xe005a00f003c06902fa07302191540efe1ae0bd5),
  (8855, 0xf005900f003c06802f707302161550ef31ad0bcc),
  (8865, 0xe005900f003b06802f307202141540ee91ac0bc3),
  (8875, 0xf005800f003b06702f007202111530edf1ab0bba),
  (8885, 0xe005800e003b06702ec071020f1530ed51ab0bb1),
  (8895, 0xf005700f003a06702e9071020c1520ecb1aa0ba8),
  (8905, 0xe005700f003a06702e507102091520ec11aa0b9f),
  (8915, 0xe005600e003a06602e207002071520eb61a90b96),
  (8925, 0xe005600f003906502df07002041520eac1a80b8d),
  (8935, 0xe005500e003906502db06f02021510ea21a70b85)] = true := by
  decide +kernel

private theorem c6_142 : run g6 6 cl6 8945 [(8945, 0xe005500e003906502d806f01ff1510e981a60b7c),
  (8955, 0xe005400e003906402d506e01fd1500e8e1a60b73),
  (8965, 0xe005400e003806402d106d01fb1500e841a50b6a),
  (8975, 0xd005400e003806402ce06e01f814f0e7a1a50b61),
  (8985, 0xe005300d003806302cb06d01f614f0e701a40b58),
  (8995, 0xd005300e003706302c706d01f314e0e661a30b50),
  (9005, 0xe005200e003706302c406c01f114e0e5c1a30b47),
  (9015, 0xd005200d003706202c106c01ee14e0e521a20b3e),
  (9025, 0xe005100e003606202be06b01ec14d0e481a10b36),
  (9035, 0xd005100e003606202ba06a01ea14d0e3e1a00b2d),
  (9045, 0xe005000d003606102b706b01e714c0e351a00b24),
  (9055, 0xd005000d003606102b406a01e514b0e2b19f0b1c)] = true := by
  decide +kernel

private theorem c6_143 : run g6 6 cl6 9065 [(9065, 0xd005000d003506002b106901e314b0e2119f0b13),
  (9075, 0xd004f00d003506002ae06901e014b0e1719e0b0a),
  (9085, 0xd004f00d003505f02ab06901de14b0e0d19d0b02),
  (9095, 0xd004e00d003405f02a806801dc1490e0419d0af9),
  (9105, 0xd004e00d003406002a406801d91490dfa19c0af1),
  (9115, 0xd004d00d003405f02a106801d71490df019b0ae8),
  (9125, 0xd004d00c003405f029e06701d51490de619a0ae0),
  (9135, 0xc004d00d003305e029b06601d31480ddd19a0ad7),
  (9145, 0xd004c00d003305e029806601d01470dd31990acf),
  (9155, 0xc004c00c003305d029506601ce1470dc91990ac6),
  (9165, 0xd004b00d003205d029206501cc1460dc01980abe),
  (9175, 0xc004b00d003205d028f06501ca1460db61980ab5)] = true := by
  decide +kernel

private theorem c6_144 : run g6 6 cl6 9185 [(9185, 0xc004b00c003205c028c06401c81460dac1970aad),
  (9195, 0xc004a00c003205c028906401c51450da31960aa5),
  (9205, 0xc004a00d003105c028606401c31450d991960a9c),
  (9215, 0xc004900c003105b028306301c11440d901950a94),
  (9225, 0xc004900c003105b028006301bf1440d861940a8c),
  (9235, 0xc004900c003105b027d06201bd1430d7d1930a84),
  (9245, 0xc004800c003005b027a06201bb1430d731930a7b),
  (9255, 0xc004800c0030059027806101b91420d6a1920a73),
  (9265, 0xc004700c0030059027506201b61420d601910a6b),
  (9275, 0xc004700c002f059027206101b41420d571900a63),
  (9285, 0xb004700c002f059026f06101b21410d4e1900a5a),
  (9295, 0xc004600c002f059026c06001b01410d4418f0a52)] = true := by
  decide +kernel

private theorem c6_145 : run g6 6 cl6 9305 [(9305, 0xb004600b002f059026906001ae1400d3b18e0a4a),
  (9315, 0xb004600c002e057026705f01ac1400d3118e0a42),
  (9325, 0xc004500c002e057026405f01aa13f0d2818d0a3a),
  (9335, 0xb004500b002e057026105e01a813f0d1f18c0a32),
  (9345, 0xc004400b002e057025e05e01a613e0d1618b0a2a),
  (9355, 0xb004400b002e057025b05e01a413e0d0c18b0a22),
  (9365, 0xb004400c002d056025905d01a213e0d0318a0a1a),
  (9375, 0xc004300b002d056025605d01a013d0cfa1890a12),
  (9385, 0xb004300b002d056025305c019e13c0cf11890a0a),
  (9395, 0xb004300b002d055025105c019c13d0ce71880a02),
  (9405, 0xb004200b002c055024e05c019a13c0cde18709fa),
  (9415, 0xb004200b002c055024b05b019813b0cd518709f2),
  (9425, 0xa004200b002c054024905b019613b0ccc18609ea)] = true := by
  decide +kernel

private theorem c6_146 : run g6 6 cl6 9435 [(9435, 0xb004100a002c054024605b019413a0cc318609e2),
  (9445, 0xb004100b002b054024305b019213a0cba18509da),
  (9455, 0xa004100b002b053024105a01901390cb118409d3),
  (9465, 0xb004000b002b053023e059018f1380ca818309cb),
  (9475, 0xb004000a002b053023b059018d1390c9e18309c3),
  (9485, 0xa004000b002a0520239058018b1380c9518209bb),
  (9495, 0xb003f00b002a052023605801891380c8c18209b3),
  (9505, 0xa003f00b002a051023405801871380c8318009ac),
  (9515, 0xa003f00a002a052023105801851360c7b18009a4),
  (9525, 0xb003e00a002a051022f05801831360c7217f099c),
  (9535, 0xa003e00b0029051022c05601821350c6917e0995),
  (9545, 0xa003e00a0029050022a05601801350c6017e098d),
  (9555, 0xa003d00a00290500227056017e1350c5717d0985)] = true := by
  decide +kernel

private theorem c6_147 : run g6 6 cl6 9565 [(9565, 0xa003d00a002904f0225056017c1340c4e17c097e),
  (9575, 0xa003d00a00290500222056017a1340c4517c0976),
  (9585, 0xa003c00a002804f022005501791340c3c17b096e),
  (9595, 0xa003c00a002804f021d05401771330c3317a0967),
  (9605, 0xa003c00a002804e021b05401751320c2b17a095f),
  (9615, 0xa003b00a002804f021805401731320c221790958),
  (9625, 0xa003b00a002704e021605301721320c191790950),
  (9635, 0xa003b00a002704e021305301701310c101770949),
  (9645, 0x9003b00a002704e0211053016e1300c081770941),
  (9655, 0xa003a00a002704d020f053016c1300bff176093a),
  (9665, 0xa003a009002704d020c052016b1300bf61760932),
  (9675, 0x9003a00a002604d020a052016912f0bee175092b),
  (9685, 0xa003900a002604c0208052016712f0be51740924)] = true := by
  decide +kernel

private theorem c6_148 : run g6 6 cl6 9695 [(9695, 0xa003900a002604c0205051016612f0bdc174091c),
  (9705, 0x90039009002604c0203051016412e0bd41730915),
  (9715, 0x90039009002604b0201051016212e0bcb172090e),
  (9725, 0xa003800a002504b01fe050016112c0bc31720906),
  (9735, 0x9003800a002504b01fc050015f12c0bba17108ff),
  (9745, 0x90038009002504a01fa050015d12b0bb217008f8),
  (9755, 0xa0037009002504b01f704f015c12b0ba917008f0),
  (9765, 0x90037009002504a01f504f015a12b0ba116f08e9),
  (9775, 0x90037009002504a01f304f015812b0b9816e08e2),
  (9785, 0x90037009002404901f104e015712a0b9016d08db),
  (9795, 0x90036009002404901ef04e015512a0b8716c08d4),
  (9805, 0x90036009002404901ec04d01541290b7f16c08cc),
  (9815, 0x90036009002404901ea04d01521290b7616b08c5),
  (9825, 0x90035009002404801e804d01501280b6e16b08be)] = true := by
  decide +kernel

private theorem c6_149 : run g6 6 cl6 9835 [(9835, 0x90035009002304801e604d014f1270b6616a08b7),
  (9845, 0x90035009002304701e404d014d1280b5d16908b0),
  (9855, 0x80035009002304801e104c014c1270b5516808a9),
  (9865, 0x90034009002304701df04c014a1260b4d16808a2),
  (9875, 0x90034008002304701dd04b01491260b44167089b),
  (9885, 0x80034008002304701db04b01471250b3c1660894),
  (9895, 0x80034009002204601d904a01461250b34165088d),
  (9905, 0x90033009002204601d704b01441240b2c1650886),
  (9915, 0x90033009002204501d504a01431240b23164087f),
  (9925, 0x80033008002204501d304a01411240b1b1640878),
  (9935, 0x80033008002204601d004901401230b131630871),
  (9945, 0x90032009002104501ce049013e1220b0b162086a),
  (9955, 0x80032009002104501cc049013d1220b031620863),
  (9965, 0x80032008002104501ca049013b1210afb160085d)] = true := by
  decide +kernel

private theorem c6_150 : run g6 6 cl6 9975 [(9975, 0x80032008002104401c8048013a1210af31600856),
  (9985, 0x80031008002104401c604801381200aeb15f084f),
  (9995, 0x80031008002104401c404801371210ae215f0848),
  (10005, 0x80031008002104301c204701361200ada15e0841),
  (10015, 0x80031008002004301c004701341200ad215d083b),
  (10025, 0x80030008002004301be046013311f0aca15c0834),
  (10035, 0x80030008002004301bc047013111f0ac215c082d),
  (10045, 0x80030008002004201ba046013011e0aba15b0826),
  (10055, 0x80030008002004201b8046012e11e0ab215a0820),
  (10065, 0x8002f007002004201b6046012d11c0aab15a0819),
  (10075, 0x8002f008001f04201b4045012c11c0aa31590812),
  (10085, 0x8002f008001f04201b2045012a11c0a9b158080c),
  (10095, 0x7002f008001f04101b0045012911b0a931580805),
  (10105, 0x8002e008001f04001af044012811b0a8b15707fe)] = true := by
  decide +kernel

private theorem c6_151 : run g6 6 cl6 10115 [(10115, 0x8002e008001f04001ad044012611b0a8315607f8),
  (10125, 0x8002e007001f04001ab044012511a0a7b15607f1),
  (10135, 0x7002e008001e04001a904301241190a7415507eb),
  (10145, 0x7002e008001e04001a704401221190a6c15407e4),
  (10155, 0x8002d008001e04001a504301211180a6415307de),
  (10165, 0x8002d008001e04001a304201201180a5c15307d7),
  (10175, 0x7002d007001e03f01a1043011e1170a5515207d1),
  (10185, 0x7002d007001e03e01a0042011d1170a4d15207ca),
  (10195, 0x8002c007001e03e019e042011c1170a4515107c4),
  (10205, 0x8002c008001d03e019c042011a1170a3d15107bd),
  (10215, 0x7002c008001d03e019a04101191150a3614f07b7),
  (10225, 0x7002c007001d03e019804101181150a2e14e07b1),
  (10235, 0x7002c007001d03e019604001171140a2714e07aa),
  (10245, 0x8002b007001d03d019504101151140a1f14d07a4),
  (10255, 0x7002b007001d03d019304001141140a1714c079e)] = true := by
  decide +kernel

private theorem c6_152 : run g6 6 cl6 10265 [(10265, 0x7002b007001d03d019104001131130a1014c0797),
  (10275, 0x7002b008001c03d018f04001111130a0814b0791),
  (10285, 0x7002b007001c03c018e04001101120a0114a078b),
  (10295, 0x7002a007001c03c018c03f010f11209f91490785),
  (10305, 0x7002a007001c03c018a03f010e11109f214a077e),
  (10315, 0x7002a007001c03c018803e010d11109ea1490778),
  (10325, 0x7002a007001c03b018703f010b11009e31480772),
  (10335, 0x6002a007001c03b018503e010a11009db147076c),
  (10345, 0x70029007001b03b018303e010910f09d41460766),
  (10355, 0x70029007001b03a018203d010810e09cd146075f),
  (10365, 0x70029007001b03a018003d010710f09c51450759),
  (10375, 0x70029007001b03a017e03e010510e09be1450753),
  (10385, 0x60029007001b03a017d03d010410e09b6144074d),
  (10395, 0x70028007001b03a017b03d010310d09af1430747),
  (10405, 0x70028006001b03a017903c010210c09a81420741)] = true := by
  decide +kernel

private theorem c6_153 : run g6 6 cl6 10415 [(10415, 0x70028006001b039017803c010110d09a0142073b),
  (10425, 0x60028007001a039017603b010010c09991410735),
  (10435, 0x60028007001a039017403c00fe10b0992140072f),
  (10445, 0x70027007001a038017303c00fd10a098b13f0729),
  (10455, 0x70027007001a038017103b00fc10b098313f0723),
  (10465, 0x70027006001a039016f03b00fb10a097c13e071d),
  (10475, 0x60027006001a038016e03b00fa109097513e0717),
  (10485, 0x60027006001a038016c03a00f9109096e13d0711),
  (10495, 0x70026006001a037016b03a00f8108096713c070b),
  (10505, 0x700260070019037016903900f7107096013c0705),
  (10515, 0x600260070019037016803a00f5107095913b06ff),
  (10525, 0x600260070019037016603a00f4107095113a06fa),
  (10535, 0x600260060019037016403900f3107094a13906f4),
  (10545, 0x600260060019036016303900f2106094313906ee),
  (10555, 0x700250060019037016103900f1106093c13806e8),
  (10565, 0x600250060019036016003900f0105093513806e2)] = true := by
  decide +kernel

private theorem c6_154 : run g6 6 cl6 10575 [(10575, 0x600250060019036015e03800ef105092e13606dd),
  (10585, 0x600250070018035015d03800ee104092713606d7),
  (10595, 0x600250070018036015b03800ed104092013506d1),
  (10605, 0x700240060018035015a03700ec103091913506cb),
  (10615, 0x600240060018035015803700eb103091213406c6),
  (10625, 0x600240060018035015703700ea102090b13306c0),
  (10635, 0x600240060018035015503700e9101090513306ba),
  (10645, 0x600240060018034015403600e810108fe13206b5),
  (10655, 0x600240060018035015203600e710008f713106af),
  (10665, 0x600230060018034015103600e610008f013106a9),
  (10675, 0x600230060017034014f03600e510008e913006a4),
  (10685, 0x600230060017034014e03500e40ff08e2130069e),
  (10695, 0x600230060017033014d03500e30ff08db12e0699),
  (10705, 0x600230060017033014b03500e20fe08d512e0693),
  (10715, 0x500230060017033014a03500e10fe08ce12d068e),
  (10725, 0x600220060017033014803400e00fd08c712d0688)] = true := by
  decide +kernel

private theorem c6_155 : run g6 6 cl6 10735 [(10735, 0x600220060017032014703400df0fd08c012c0683),
  (10745, 0x600220050017033014503400de0fc08ba12b067d),
  (10755, 0x600220050017032014403400dd0fc08b312a0678),
  (10765, 0x600220060016032014303400dc0fc08ac12a0672),
  (10775, 0x500220060016032014103300db0fb08a6129066d),
  (10785, 0x500220060016031014003300da0fa089f1290667),
  (10795, 0x600210060016031013f03300d90fa08981280662),
  (10805, 0x600210060016031013d03300d80f90892127065d),
  (10815, 0x600210050016031013c03300d70f9088b1270657),
  (10825, 0x500210050016031013a03300d60f808851260652),
  (10835, 0x500210050016031013903300d50f8087e125064d),
  (10845, 0x500210050016030013803200d40f708781250647),
  (10855, 0x600200050016031013603200d30f708711240642),
  (10865, 0x600200060015030013503200d20f6086b123063d),
  (10875, 0x600200060015030013403200d10f608641230637),
  (10885, 0x500200060015030013203200d00f5085e1220632),
  (10895, 0x500200050015030013103200cf0f50857121062d)] = true := by
  decide +kernel

private theorem c6_156 : run g6 6 cl6 10905 [(10905, 0x50020005001502f013003100cf0f408511200628),
  (10915, 0x50020005001502f012f03100ce0f4084a1200622),
  (10925, 0x6001f005001502f012d03000cd0f40844120061d),
  (10935, 0x6001f005001502f012c03000cc0f4083d11f0618),
  (10945, 0x5001f005001502e012b03000cb0f3083711e0613),
  (10955, 0x5001f005001502f012903000ca0f2083111d060e),
  (10965, 0x5001f006001402e012803000c90f2082a11c0609),
  (10975, 0x5001f006001402e012703000c80f1082411c0604),
  (10985, 0x5001f005001402e012603000c70f1081e11c05fe),
  (10995, 0x6001e005001402e012402f00c70f1081711b05f9),
  (11005, 0x5001e005001402e012302f00c60f0081111a05f4),
  (11015, 0x5001e005001402d012202f00c50ef080b11a05ef),
  (11025, 0x5001e005001402d012102f00c40ef080511905ea),
  (11035, 0x5001e005001402c012002f00c30ee07ff11805e5),
  (11045, 0x5001e005001402d011e02f00c20ee07f811805e0),
  (11055, 0x5001e005001402d011d02f00c10ee07f211705db),
  (11065, 0x5001d004001402c011c02e00c10ed07ec11605d6)] = true := by
  decide +kernel

private theorem c6_157 : run g6 6 cl6 11075 [(11075, 0x5001d005001302c011b02e00c00ec07e611605d1),
  (11085, 0x5001d005001302c011a02e00bf0ec07e011505cc),
  (11095, 0x5001d005001302c011802e00be0eb07da11505c7),
  (11105, 0x5001d005001302c011702e00bd0ec07d311305c3),
  (11115, 0x5001d005001302c011602d00bd0eb07cd11205be),
  (11125, 0x4001d005001302b011502d00bc0ea07c711205b9),
  (11135, 0x4001d005001302b011402d00bb0ea07c111105b4),
  (11145, 0x5001c005001302c011202d00ba0e907bb11105af),
  (11155, 0x5001c005001302b011102d00b90e907b511005aa),
  (11165, 0x5001c004001302b011002c00b90e807af11005a5),
  (11175, 0x5001c004001302b010f02c00b80e807a910f05a1),
  (11185, 0x5001c005001202a010e02c00b70e807a310e059c),
  (11195, 0x4001c005001202a010d02c00b60e7079d10e0597),
  (11205, 0x4001c005001202a010c02c00b50e7079710d0592),
  (11215, 0x4001c0050012029010b02b00b50e6079110c058e),
  (11225, 0x5001b005001202a010902b00b40e6078b10c0589),
  (11235, 0x5001b005001202a010802b00b30e5078610b0584),
  (11245, 0x5001b005001202a010702b00b20e4078010b057f)] = true := by
  decide +kernel

private theorem c6_158 : run g6 6 cl6 11255 [(11255, 0x5001b0040012029010602a00b20e4077a10a057b),
  (11265, 0x4001b0040012029010502a00b10e407741090576),
  (11275, 0x4001b0040012029010402a00b00e3076e1090571),
  (11285, 0x4001b0040012029010302a00af0e30768108056d),
  (11295, 0x4001b0040012028010202900af0e207631070568),
  (11305, 0x5001a0050011028010102a00ae0e1075d1060564),
  (11315, 0x5001a0050011028010002a00ad0e10757106055f),
  (11325, 0x5001a005001102800ff02a00ac0e10751106055a),
  (11335, 0x4001a005001102800fd02900ac0e0074c1050556),
  (11345, 0x4001a005001102800fc02900ab0e007461040551),
  (11355, 0x4001a004001102800fb02900aa0df0740103054d),
  (11365, 0x4001a004001102800fa02900a90df073a1030548),
  (11375, 0x4001a004001102800f902800a90de07351020544),
  (11385, 0x4001a004001102700f802800a80de072f102053f),
  (11395, 0x50019004001102700f702900a70de0729101053b),
  (11405, 0x50019004001102700f602800a70dd07241010536),
  (11415, 0x40019004001102700f502800a60dd071e1000532),
  (11425, 0x40019004001102700f402800a50dc0719100052d)] = true := by
  decide +kernel

private theorem c6_159 : run g6 6 cl6 11435 [(11435, 0x40019005001002700f302800a40dc07130ff0529),
  (11445, 0x40019005001002600f202700a40dc070d0fd0525),
  (11455, 0x40019005001002600f102700a30db07080fd0520),
  (11465, 0x40019004001002600f002800a20db07020fc051c),
  (11475, 0x40019004001002600ef02700a20da06fd0fc0518),
  (11485, 0x50018004001002600ee02700a10da06f70fc0513),
  (11495, 0x40018004001002600ed02700a00d906f20fb050f),
  (11505, 0x40018004001002600ec02600a00d906ec0fa050b),
  (11515, 0x40018004001002600eb026009f0d806e70fa0506),
  (11525, 0x40018004001002500ea027009e0d706e20f90502),
  (11535, 0x40018004001002500e9026009e0d706dc0f804fe),
  (11545, 0x40018004001002500e8026009d0d606d70f804f9),
  (11555, 0x40018004001002500e7026009c0d606d10f704f5),
  (11565, 0x40018004001002500e6025009c0d606cc0f604f1),
  (11575, 0x40017004000f02400e6026009b0d506c70f604ed),
  (11585, 0x40017004000f02400e5026009a0d506c10f504e9),
  (11595, 0x40017004000f02400e4025009a0d406bc0f504e4),
  (11605, 0x40017004000f02400e302500990d306b70f404e0),
  (11615, 0x40017004000f02400e202400990d406b10f304dc)] = true := by
  decide +kernel

private theorem c6_160 : run g6 6 cl6 11625 [(11625, 0x40017004000f02400e102500980d306ac0f304d8),
  (11635, 0x40017004000f02400e002500970d206a70f204d4),
  (11645, 0x40017004000f02400df02400970d206a20f104d0),
  (11655, 0x30017004000f02300de02400960d2069c0f104cb),
  (11665, 0x30017004000f02300dd02500950d106970f104c7),
  (11675, 0x40016004000f02300dc02400950d106920f004c3),
  (11685, 0x40016004000f02300db02400940d0068d0ef04bf),
  (11695, 0x40016003000f02200db02300940d006870ef04bb),
  (11705, 0x40016003000f02200da02400930d006820ee04b7),
  (11715, 0x40016003000f02200d902400920cf067d0ed04b3),
  (11725, 0x40016004000e02200d802300920ce06780ed04af),
  (11735, 0x40016004000e02200d702300910ce06730ec04ab),
  (11745, 0x30016004000e02200d602300910cd066e0ec04a7),
  (11755, 0x30016004000e02200d502300900cd06690eb04a3),
  (11765, 0x30016004000e02200d4023008f0cc06640ea049f),
  (11775, 0x40015004000e02100d4022008f0cc065f0ea049b),
  (11785, 0x40015004000e02100d3023008e0cb065a0e90497),
  (11795, 0x40015004000e02100d2022008e0cb06550e90493),
  (11805, 0x40015004000e02100d1022008d0ca06500e8048f),
  (11815, 0x40015004000e02100d0022008c0ca064b0e8048b)] = true := by
  decide +kernel

private theorem c6_161 : run g6 6 cl6 11825 [(11825, 0x40015003000e02100cf022008c0c906460e60488),
  (11835, 0x40015003000e02100ce022008b0c906410e60484),
  (11845, 0x30015003000e02000ce021008b0c9063c0e50480),
  (11855, 0x30015003000e02100cd022008a0c806370e5047c),
  (11865, 0x30015003000e02100cc021008a0c806320e50478),
  (11875, 0x30015003000e02100cb02100890c7062d0e40474),
  (11885, 0x30015003000e02100ca02200880c706280e30471),
  (11895, 0x40014004000d02000ca02100880c706230e2046d),
  (11905, 0x40014004000d02000c902100870c6061e0e20469),
  (11915, 0x40014004000d02000c802100870c606190e20465),
  (11925, 0x40014004000d02000c702100860c606140e10461),
  (11935, 0x30014004000d02000c602000860c506100e0045e),
  (11945, 0x30014004000d01f00c602100850c4060b0e0045a),
  (11955, 0x30014004000d01f00c502000850c406060df0456),
  (11965, 0x30014003000d01f00c402000840c406010de0453),
  (11975, 0x30014003000d01f00c302000840c405fc0de044f),
  (11985, 0x30014003000d02000c202000830c205f80de044b),
  (11995, 0x30014003000d01f00c202000820c205f30dd0447),
  (12005, 0x40013003000d01f00c102000820c205ee0dc0444),
  (12015, 0x40013003000d01f00c002000810c205e90dc0440)] = true := by
  decide +kernel

private theorem c6_162 : run g6 6 cl6 12025 [(12025, 0x40013003000d01f00bf01f00810c105e50db043d),
  (12035, 0x40013003000d01e00bf02000800c105e00db0439),
  (12045, 0x30013003000d01e00be01f00800c105db0da0435),
  (12055, 0x30013003000d01e00bd01f007f0bf05d70d90432),
  (12065, 0x30013003000d01e00bc01f007f0bf05d20d9042e),
  (12075, 0x30013004000c01e00bc01f007e0bf05cd0d8042b),
  (12085, 0x30013004000c01e00bb01e007e0be05c90d80427),
  (12095, 0x30013004000c01e00ba01f007d0be05c40d80423),
  (12105, 0x30013003000c01e00b901e007d0bd05c00d70420),
  (12115, 0x30013003000c01d00b901f007c0bd05bb0d6041c),
  (12125, 0x30013003000c01d00b801e007c0bc05b70d50419),
  (12135, 0x40012003000c01e00b701e007b0bc05b20d50415),
  (12145, 0x30012003000c01e00b601e007b0bc05ad0d40412),
  (12155, 0x30012003000c01d00b601e007a0bb05a90d4040e),
  (12165, 0x30012003000c01d00b501e007a0bb05a40d3040b),
  (12175, 0x30012003000c01d00b401e00790ba05a00d30407),
  (12185, 0x30012003000c01d00b301d00790ba059b0d20404),
  (12195, 0x30012003000c01d00b301e00780ba05970d10401),
  (12205, 0x30012003000c01d00b201d00780b905930d103fd),
  (12215, 0x30012003000c01d00b101e00770b9058e0d003fa),
  (12225, 0x30012003000c01c00b101d00770b8058a0d003f6)] = true := by
  decide +kernel

private theorem c6_163 : run g6 6 cl6 12235 [(12235, 0x30012003000c01c00b001d00760b805850cf03f3),
  (12245, 0x30012003000c01d00af01d00760b705810ce03f0),
  (12255, 0x30012003000c01c00af01d00750b7057c0cf03ec),
  (12265, 0x30011003000b01c00ae01d00750b705780ce03e9),
  (12275, 0x30011003000b01c00ad01c00750b605740cd03e6),
  (12285, 0x30011003000b01b00ad01c00740b6056f0cd03e2),
  (12295, 0x30011003000b01c00ac01c00740b5056b0cc03df),
  (12305, 0x30011003000b01c00ab01c00730b505670cb03dc),
  (12315, 0x30011003000b01b00ab01c00730b505620cb03d8),
  (12325, 0x30011003000b01b00aa01c00720b4055e0cb03d5),
  (12335, 0x30011003000b01b00a901c00720b3055a0ca03d2),
  (12345, 0x30011003000b01b00a901c00710b305560c903cf),
  (12355, 0x30011003000b01b00a801c00710b305510c903cb),
  (12365, 0x30011003000b01b00a701c00700b2054d0c803c8),
  (12375, 0x30011003000b01a00a701b00700b205490c803c5),
  (12385, 0x20011003000b01b00a601b00700b105450c703c2),
  (12395, 0x20011003000b01b00a501b006f0b205400c703be),
  (12405, 0x30010003000b01a00a501b006f0b1053c0c603bb),
  (12415, 0x30010003000b01a00a401b006e0b005380c603b8),
  (12425, 0x30010003000b01b00a301b006e0b005340c503b5),
  (12435, 0x30010002000b01a00a301b006d0af05300c403b2),
  (12445, 0x30010002000b01a00a201b006d0af052c0c403af)] = true := by
  decide +kernel

private theorem c6_164 : run g6 6 cl6 12455 [(12455, 0x30010002000b01b00a101a006d0af05270c403ab),
  (12465, 0x30010002000b01a00a101b006c0af05230c303a8),
  (12475, 0x30010002000b01a00a001a006c0ae051f0c303a5),
  (12485, 0x30010003000a01900a001b006b0ad051b0c203a2),
  (12495, 0x30010003000a01a009f01a006b0ad05170c1039f),
  (12505, 0x30010003000a01a009e01b006a0ad05130c1039c),
  (12515, 0x20010003000a019009e01a006a0ac050f0c00399),
  (12525, 0x20010003000a01a009d019006a0ac050b0c00396),
  (12535, 0x20010003000a019009d01a00690ab05070bf0393),
  (12545, 0x20010003000a019009c01900690ab05030bf0390),
  (12555, 0x3000f003000a019009b01a00680aa04ff0be038d),
  (12565, 0x3000f003000a019009b01900680aa04fb0bd038a),
  (12575, 0x3000f003000a019009a01900680aa04f70bd0387),
  (12585, 0x3000f003000a018009a01900670a904f30bc0384),
  (12595, 0x3000f003000a019009901900670a904ef0bc0381),
  (12605, 0x3000f003000a019009801900660a804eb0bb037e),
  (12615, 0x3000f003000a018009801900660a804e70bb037b),
  (12625, 0x3000f002000a019009701800660a804e30ba0378),
  (12635, 0x3000f002000a018009701900650a704df0ba0375),
  (12645, 0x2000f002000a018009601800650a704db0ba0372),
  (12655, 0x2000f002000a019009501900640a704d70b9036f),
  (12665, 0x2000f002000a018009501900640a604d40b9036c),
  (12675, 0x2000f002000a018009401800640a504d00b80369)] = true := by
  decide +kernel

private theorem c6_165 : run g6 6 cl6 12685 [(12685, 0x2000f002000a018009401900630a504cc0b80366),
  (12695, 0x2000f002000a018009301800630a504c80b80363),
  (12705, 0x2000f002000a017009301900620a504c40b70360),
  (12715, 0x2000f002000a018009201800620a404c00b7035d),
  (12725, 0x3000e0030009018009101800620a304bd0b5035b),
  (12735, 0x3000e0030009017009101800610a304b90b50358),
  (12745, 0x3000e0030009018009001800610a304b50b50355),
  (12755, 0x3000e0030009017009001700610a304b10b40352),
  (12765, 0x3000e0030009018008f01800600a204ae0b4034f),
  (12775, 0x3000e0030009017008f01700600a104aa0b4034c),
  (12785, 0x3000e0030009017008e018005f0a104a60b3034a),
  (12795, 0x2000e0030009017008e017005f0a104a20b20347),
  (12805, 0x2000e0030009017008d017005f0a0049f0b20344),
  (12815, 0x2000e0030009016008d018005e0a0049b0b20341),
  (12825, 0x2000e0020009017008c017005e0a004970b0033f),
  (12835, 0x2000e0020009016008c017005e09f04940b0033c),
  (12845, 0x2000e0020009017008b017005d09f04900b00339),
  (12855, 0x2000e0020009017008a017005d09f048c0b00336),
  (12865, 0x2000e0020009016008a016005d09e04890af0334),
  (12875, 0x2000e00200090170089017005c09e04850ae0331),
  (12885, 0x2000e00200090160089016005c09e04810ae032e),
  (12895, 0x3000d00200090170088017005b09d047e0ae032b),
  (12905, 0x3000d00200090160088017005b09d047a0ad0329),
  (12915, 0x3000d00200090160087016005b09c04770ad0326)] = true := by
  decide +kernel

private theorem c6_166 : run g6 6 cl6 12925 [(12925, 0x3000d00200090160087017005a09c04730ad0323),
  (12935, 0x3000d00200090160086016005a09b04700ab0321),
  (12945, 0x3000d00200090160086016005a09b046c0ab031e),
  (12955, 0x2000d00200090160085016005909b04680aa031c),
  (12965, 0x2000d00200090150085016005909a04650aa0319),
  (12975, 0x2000d00200090160084016005909a04610aa0316),
  (12985, 0x2000d002000901500840160058099045e0a90314),
  (12995, 0x2000d00300080160083016005809a045a0a90311),
  (13005, 0x2000d00300080150083015005809904570a9030e),
  (13015, 0x2000d00300080160082016005709904530a8030c),
  (13025, 0x2000d00300080150082016005709804500a80309),
  (13035, 0x2000d003000801500810150057097044d0a70307),
  (13045, 0x2000d00300080150081016005609704490a70304),
  (13055, 0x2000d00200080150080015005609704460a60302),
  (13065, 0x2000d00200080150080015005609704420a602ff),
  (13075, 0x2000d0020008015007f0160055096043f0a502fd),
  (13085, 0x2000d0020008015007f0150055095043c0a502fa),
  (13095, 0x3000c0020008014007f015005509604380a402f8),
  (13105, 0x3000c0020008015007e015005409504350a402f5),
  (13115, 0x2000c0020008014007e015005409504310a302f3),
  (13125, 0x2000c0020008015007d0150054094042e0a302f0),
  (13135, 0x2000c0020008014007d0140054094042b0a202ee),
  (13145, 0x2000c0020008014007c015005309404270a202eb),
  (13155, 0x2000c0020008014007c014005309304240a102e9),
  (13165, 0x2000c0020008014007b014005309304210a102e6)] = true := by
  decide +kernel

private theorem c6_167 : run g6 6 cl6 13175 [(13175, 0x2000c0020008014007b0150052093041d0a002e4),
  (13185, 0x2000c0020008014007a0140052092041a0a002e1),
  (13195, 0x2000c0020008014007a014005209204170a002df),
  (13205, 0x2000c00200080140079014005109104140a002dc),
  (13215, 0x2000c002000801400790140051091041009f02da),
  (13225, 0x2000c002000801300790140051091040d09e02d8),
  (13235, 0x2000c002000801400780140050090040a09e02d5),
  (13245, 0x2000c002000801300780140050090040709d02d3),
  (13255, 0x2000c00200080140077014005008f040409d02d1),
  (13265, 0x2000c00200080130077013005008f040009d02ce),
  (13275, 0x2000c00200080140076014004f08f03fd09c02cc),
  (13285, 0x2000c00200080130076013004f08e03fa09c02c9),
  (13295, 0x2000c00200080140075013004f08e03f709b02c7),
  (13305, 0x2000b00200070130075014004e08d03f409b02c5),
  (13315, 0x2000b00200070130075013004e08e03f009b02c2),
  (13325, 0x2000b00200070130074013004e08d03ed09a02c0),
  (13335, 0x2000b00200070130074013004e08d03ea09902be),
  (13345, 0x2000b00200070130073013004d08c03e709902bc),
  (13355, 0x2000b00200070130073013004d08c03e409902b9),
  (13365, 0x2000b00200070130072013004d08b03e109802b7),
  (13375, 0x2000b00200070130072013004c08b03de09802b5),
  (13385, 0x2000b00200070120072013004c08b03db09802b2),
  (13395, 0x2000b00200070130071013004c08a03d809702b0),
  (13405, 0x2000b00200070120071012004c08a03d509702ae),
  (13415, 0x2000b00200070130070013004b08903d209602ac),
  (13425, 0x2000b00200070120070013004b08a03ce09602a9)] = true := by
  decide +kernel

private theorem c6_168 : run g6 6 cl6 13435 [(13435, 0x2000b00200070120070012004b08a03cb09602a7),
  (13445, 0x2000b0020007012006f013004a08903c809502a5),
  (13455, 0x2000b0020007012006f013004a08903c509402a3),
  (13465, 0x2000b0020007012006e012004a08803c209402a1),
  (13475, 0x2000b0020007012006e012004a08803bf094029e),
  (13485, 0x2000b0020007012006e012004908803bc093029c),
  (13495, 0x2000b0020007012006d012004908703b9093029a),
  (13505, 0x1000b0020007012006d012004908603b70920298),
  (13515, 0x1000b0020007012006c012004908603b40920296),
  (13525, 0x1000b0020007012006c012004808603b10920293),
  (13535, 0x2000a0020007011006c012004808503ae0920291),
  (13545, 0x2000a0020007012006b012004808503ab091028f),
  (13555, 0x2000a0020007011006b012004708503a8090028d),
  (13565, 0x2000a0020007012006a012004708503a5090028b),
  (13575, 0x2000a0020007011006a012004708403a208f0289),
  (13585, 0x2000a0010007011006a0110047084039f08f0287),
  (13595, 0x2000a001000701200690120046084039c08e0285),
  (13605, 0x2000a001000701100690120046084039908e0283),
  (13615, 0x2000a001000701100690110046082039708e0280),
  (13625, 0x2000a001000701100680110046082039408e027e),
  (13635, 0x2000a001000701100680120045082039108d027c),
  (13645, 0x2000a001000701100670110045082038e08d027a),
  (13655, 0x2000a001000701100670110045082038b08d0278),
  (13665, 0x2000a002000601100670110045082038808c0276),
  (13675, 0x2000a002000601100660110044080038608c0274),
  (13685, 0x2000a002000601100660110044080038308b0272),
  (13695, 0x2000a002000601000660110044080038008b0270)] = true := by
  decide +kernel

private theorem c6_169 : run g6 6 cl6 13705 [(13705, 0x2000a002000601100650100044080037d08a026e),
  (13715, 0x1000a002000601000650110043080037a08a026c),
  (13725, 0x1000a00200060110064011004307f037808a026a),
  (13735, 0x1000a00200060110064011004307f03750890268),
  (13745, 0x1000a00200060100064010004307f03720890266),
  (13755, 0x1000a00200060110063011004207e03700880264),
  (13765, 0x1000a00200060100063011004207e036d0880262),
  (13775, 0x1000a00200060100063010004207e036a0880260),
  (13785, 0x1000a00200060100062010004207e0367087025e),
  (13795, 0x2000900200060100062011004107d0365087025c),
  (13805, 0x2000900200060100062010004107d0362087025a),
  (13815, 0x2000900200060100061010004107d035f0860258),
  (13825, 0x2000900200060100061010004107c035d0860256),
  (13835, 0x20009002000600f0061010004107c035a0860254),
  (13845, 0x2000900200060100060010004007c03570850252),
  (13855, 0x2000900200060100060010004007b03550850250),
  (13865, 0x20009002000600f0060010004007b0352085024e),
  (13875, 0x200090020006010005f00f004007b034f083024d),
  (13885, 0x20009002000600f005f010003f07a034d083024b),
  (13895, 0x20009002000600f005f010003f07a034a0830249),
  (13905, 0x200090020006010005e010003f07903480830247),
  (13915, 0x20009001000600f005e00f003f07903450820245),
  (13925, 0x20009001000600f005e00f003f07903420820243),
  (13935, 0x200090010006010005d010003e07803400820241),
  (13945, 0x20009001000600f005d010003e078033d082023f),
  (13955, 0x20009001000600f005d00f003e078033b081023e),
  (13965, 0x10009001000600f005c00f003e0780338080023c),
  (13975, 0x10009001000600f005c010003d0770336080023a)] = true := by
  decide +kernel

private theorem c6_170 : run g6 6 cl6 13985 [(13985, 0x10009001000600f005c00f003d07703330800238),
  (13995, 0x10009001000600f005b00f003d07603310800236),
  (14005, 0x10009001000600f005b00f003d076032e0800234),
  (14015, 0x10009001000600f005b00f003d076032c07e0233),
  (14025, 0x10009001000600f005a00f003c076032907e0231),
  (14035, 0x10009001000600f005a00f003c075032707e022f),
  (14045, 0x10009001000600e005a00f003c075032407e022d),
  (14055, 0x10009001000600f005900f003c074032207e022b),
  (14065, 0x10009001000600f005900f003b075031f07d022a),
  (14075, 0x10009001000600e005900f003b074031d07c0228),
  (14085, 0x10009001000600f005800f003b074031a07c0226),
  (14095, 0x20008002000500f005800f003b073031807c0224),
  (14105, 0x20008002000500e005800e003b074031507b0223),
  (14115, 0x20008002000500f005700f003a073031307b0221),
  (14125, 0x20008002000500f005700f003a072031107b021f),
  (14135, 0x20008002000500e005700e003a072030e07b021d),
  (14145, 0x20008002000500e005700e003a072030c07a021c),
  (14155, 0x20008002000500e005600e003a072030907a021a),
  (14165, 0x20008002000500e005600f0039071030707a0218),
  (14175, 0x20008002000500e005600e0039071030507a0216),
  (14185, 0x20008002000500e005500e003907103020790215),
  (14195, 0x20008002000500e005500e003907003000780213),
  (14205, 0x20008002000500e005500e003907102fd0780211),
  (14215, 0x20008002000500e005400e003807002fb0770210),
  (14225, 0x10008002000500e005400e003806f02f9077020e),
  (14235, 0x10008002000500e005400e003807002f6077020c),
  (14245, 0x10008002000500d005400e003806f02f4076020b),
  (14255, 0x10008002000500e005300d003806f02f20760209),
  (14265, 0x10008002000500e005300e003706f02ef0760207),
  (14275, 0x10008002000500d005300e003706e02ed0750206)] = true := by
  decide +kernel

private theorem c6_171 : run g6 6 cl6 14285 [(14285, 0x10008001000500e005200e003706e02eb0750204),
  (14295, 0x10008001000500e005200e003706d02e90750202),
  (14305, 0x10008001000500d005200d003706e02e60740201),
  (14315, 0x10008001000500d005200e003606d02e407401ff),
  (14325, 0x10008001000500e005100e003606d02e207401fd),
  (14335, 0x10008001000500d005100e003606c02e007401fc),
  (14345, 0x10008001000500d005100d003606c02dd07401fa),
  (14355, 0x10008001000500e005000d003606c02db07301f9),
  (14365, 0x10008001000500d005000d003606b02d907301f7),
  (14375, 0x10008001000500d005000e003506b02d707301f5),
  (14385, 0x10008001000500d005000d003506b02d407201f4),
  (14395, 0x10008001000500d004f00d003506b02d207201f2),
  (14405, 0x10008001000500d004f00d003506a02d007101f1),
  (14415, 0x10008001000500d004f00d003506a02ce07101ef),
  (14425, 0x20007001000500d004f00e003406902cc07101ed),
  (14435, 0x20007001000500d004e00d003406a02c907001ec),
  (14445, 0x20007001000500d004e00d003406a02c707101ea),
  (14455, 0x20007001000500d004e00d003406902c507001e9),
  (14465, 0x20007001000500d004d00d003406902c307001e7),
  (14475, 0x20007001000500d004d00c003406802c106f01e6),
  (14485, 0x20007001000500d004d00d003306802bf06f01e4),
  (14495, 0x20007001000500c004d00d003306802bc06e01e3),
  (14505, 0x20007001000500d004c00d003306802ba06e01e1),
  (14515, 0x20007001000500d004c00d003306802b806e01e0),
  (14525, 0x20007001000500c004c00c003306702b606e01de),
  (14535, 0x10007001000500c004c00d003206702b406d01dd),
  (14545, 0x10007001000500d004b00d003206602b206d01db),
  (14555, 0x10007001000500d004b00d003206602b006c01da),
  (14565, 0x10007001000500c004b00c003206602ae06c01d8),
  (14575, 0x10007001000500c004b00c003206502ac06c01d7),
  (14585, 0x10007001000500d004a00c003206602a906c01d5)] = true := by
  decide +kernel

private theorem c6_172 : run g6 6 cl6 14595 [(14595, 0x10007001000500c004a00d003106602a706b01d4),
  (14605, 0x10007001000500c004a00d003106502a506b01d2),
  (14615, 0x10007002000400c004a00c003106502a306b01d1),
  (14625, 0x10007002000400d004900c003106502a106b01cf),
  (14635, 0x10007002000400c004900c0031064029f06a01ce),
  (14645, 0x10007002000400c004900c0031064029d06a01cc),
  (14655, 0x10007002000400c004900d0030064029b06a01cb),
  (14665, 0x10007002000400c004800c0030063029906a01c9),
  (14675, 0x10007002000400c004800c0030063029706901c8),
  (14685, 0x10007002000400c004800c0030063029506801c7),
  (14695, 0x10007002000400c004800c0030063029306901c5),
  (14705, 0x10007002000400c004700c0030062029106801c4),
  (14715, 0x10007002000400c004700c002f062028f06801c2),
  (14725, 0x10007002000400c004700c002f062028d06701c1),
  (14735, 0x10007001000400b004700c002f062028b06801bf),
  (14745, 0x10007001000400c004600c002f061028906701be),
  (14755, 0x10007001000400c004600c002f061028706601bd),
  (14765, 0x10007001000400c004600b002f061028506701bb),
  (14775, 0x10007001000400b004600c002e061028306601ba),
  (14785, 0x10007001000400b004600c002e061028106501b9),
  (14795, 0x10007001000400c004500c002e060027f06601b7),
  (14805, 0x10007001000400b004500c002e060027d06501b6),
  (14815, 0x20006001000400b004500b002e05f027c06501b4),
  (14825, 0x20006001000400b004500b002e05f027a06501b3),
  (14835, 0x20006001000400c004400b002e05f027806401b2),
  (14845, 0x20006001000400b004400c002d05e027606401b0),
  (14855, 0x20006001000400b004400c002d05e027406401af),
  (14865, 0x20006001000400b004400b002d05e027206301ae),
  (14875, 0x20006001000400c004300b002d05e027006401ac),
  (14885, 0x10006001000400b004300b002d05e026e06301ab),
  (14895, 0x10006001000400b004300b002d05e026c06201aa),
  (14905, 0x10006001000400b004300b002d05e026a06301a8),
  (14915, 0x10006001000400b004300b002c05d026906201a7)] = true := by
  decide +kernel

private theorem c6_173 : run g6 6 cl6 14925 [(14925, 0x10006001000400b004200b002c05c026706201a6),
  (14935, 0x10006001000400b004200b002c05c026506201a4),
  (14945, 0x10006001000400b004200b002c05c026306101a3),
  (14955, 0x10006001000400b004200b002c05c026106101a2),
  (14965, 0x10006001000400b004100b002c05c025f06101a0),
  (14975, 0x10006001000400b004100b002b05b025e061019f),
  (14985, 0x10006001000400b004100b002b05b025c060019e),
  (14995, 0x10006001000400b004100b002b05b025a060019d),
  (15005, 0x10006001000400a004100b002b05b0258060019b),
  (15015, 0x10006001000400b004000b002b05b025605f019a),
  (15025, 0x10006001000400b004000a002b05a025505f0199),
  (15035, 0x10006001000400b004000a002b05a025305e0198),
  (15045, 0x10006001000400a004000b002a05a025105f0196),
  (15055, 0x10006001000400a004000b002a05a024f05e0195),
  (15065, 0x10006001000400b003f00b002a05a024d05e0194),
  (15075, 0x10006001000400b003f00b002a059024c05d0193),
  (15085, 0x10006001000400a003f00a002a059024a05e0191),
  (15095, 0x10006001000400a003f00a002a059024805d0190),
  (15105, 0x10006001000400b003e00a002a059024605d018f),
  (15115, 0x10006001000400b003e00b0029058024505c018e),
  (15125, 0x10006001000400a003e00b0029058024305d018c),
  (15135, 0x10006001000400a003e00b0029058024105c018b),
  (15145, 0x10006001000400a003e00a0029058023f05c018a),
  (15155, 0x10006001000400b003d00a0029057023e05b0189),
  (15165, 0x10006001000400a003d00a0029057023c05c0187),
  (15175, 0x10006001000400a003d00a0029057023a05b0186),
  (15185, 0x10006001000400a003d00a0029056023905b0185),
  (15195, 0x10006001000400a003d00b0028056023705b0184),
  (15205, 0x10006001000400b003c00a0028056023505a0183),
  (15215, 0x10006001000400a003c00a0028055023405b0181),
  (15225, 0x10006001000400a003c00a0028055023205a0180),
  (15235, 0x10006001000400a003c00a0028055023005a017f),
  (15245, 0x10006001000400a003c00a0028056022e059017e),
  (15255, 0x10006001000400a003b00a0028055022d059017d),
  (15265, 0x10006001000400a003b00a0027055022b058017c)] = true := by
  decide +kernel

private theorem c6_174 : run g6 6 cl6 15275 [(15275, 0x10006001000400a003b00a00270550229059017a),
  (15285, 0x10005001000300a003b00a002705402280590179),
  (15295, 0x100050010003009003b00a002705402260580178),
  (15305, 0x100050010003009003b00a002705302250580177),
  (15315, 0x10005001000300a003a00a002705302230570176),
  (15325, 0x10005001000300a003a009002705402210570175),
  (15335, 0x10005001000300a003a009002705302200570174),
  (15345, 0x100050010003009003a00a0026053021e0570172),
  (15355, 0x100050010003009003a00a0026053021c0570171),
  (15365, 0x10005001000300a003900a0026052021b0570170),
  (15375, 0x10005001000300a003900a00260520219056016f),
  (15385, 0x10005001000300a003900900260520218056016e),
  (15395, 0x100050010003009003900900260520216055016d),
  (15405, 0x100050010003009003900900260520214055016c),
  (15415, 0x10005001000300a003800900260510213055016b),
  (15425, 0x10005001000300a003800a002505102110550169),
  (15435, 0x100050010003009003800a002505102100550168),
  (15445, 0x100050010003009003800a0025051020e0550167),
  (15455, 0x10005001000300900380090025050020d0540166),
  (15465, 0x10005001000300900380090025050020b0540165),
  (15475, 0x10005001000300a00370090025050020a0540164),
  (15485, 0x1000500100030090037009002505002080530163),
  (15495, 0x1000500100030090037009002505002060530162),
  (15505, 0x100050010003009003700a002404f02050530161),
  (15515, 0x100050010003009003700a002405002030520160),
  (15525, 0x10005001000300a0036009002404f0202052015f),
  (15535, 0x1000500100030090036009002404f0200052015e),
  (15545, 0x1000500100030090036009002404e01ff053015c),
  (15555, 0x1000500100030090036009002404f01fd052015b),
  (15565, 0x1000500100030090036009002404e01fc052015a),
  (15575, 0x1000500100030090036009002404e01fa0520159),
  (15585, 0x1000500100030090035009002404e01f90510158),
  (15595, 0x1000500100030090035009002304e01f70510157),
  (15605, 0x1000500100030090035009002304d01f60510156),
  (15615, 0x1000500100030090035009002304d01f40510155),
  (15625, 0x1000500100030090035009002304d01f30500154)] = true := by
  decide +kernel

private theorem c6_175 : run g6 6 cl6 15635 [(15635, 0x1000500100030080035009002304d01f10500153),
  (15645, 0x1000500100030090034009002304c01f00500152),
  (15655, 0x1000500100030090034009002304c01ef0500151),
  (15665, 0x1000500100030090034008002304c01ed04f0150),
  (15675, 0x1000500100030090034008002304c01ec04f014f),
  (15685, 0x1000500100030080034009002204c01ea04f014e),
  (15695, 0x1000500100030080034009002204b01e904f014d),
  (15705, 0x1000500100030090033009002204c01e704f014c),
  (15715, 0x1000500100030090033009002204b01e604e014b),
  (15725, 0x1000500100030090033009002204b01e404e014a),
  (15735, 0x1000500100030080033008002204b01e304e0149),
  (15745, 0x1000500100030080033008002204a01e204e0148),
  (15755, 0x1000500100030080033008002204a01e004d0147),
  (15765, 0x500100030090032008002204a01df04d0146),
  (15775, 0x500100030090032009002104a01dd04d0145),
  (15785, 0x500100030090032009002104a01dc04d0144),
  (15795, 0x500100030080032009002104901db04d0143),
  (15805, 0x500100030080032008002104a01d904d0142),
  (15815, 0x500100030080032008002104901d804c0141),
  (15825, 0x500100030080032008002104901d604c0140),
  (15835, 0x500100030090031008002104901d504c013f),
  (15845, 0x500100030080031008002104801d404c013e),
  (15855, 0x1000400100030080031008002104901d204c013d),
  (15865, 0x1000400100030080031008002104801d104b013c),
  (15875, 0x1000400100030080031009002004801d004a013c),
  (15885, 0x1000400100030080031008002004801ce04a013b),
  (15895, 0x1000400100030090030008002004701cd04a013a),
  (15905, 0x1000400100030080030008002004701cc04a0139),
  (15915, 0x1000400100030080030008002004701ca04a0138),
  (15925, 0x1000400100030080030008002004701c904a0137),
  (15935, 0x1000400100030080030008002004601c80490136),
  (15945, 0x1000400100030080030008002004701c60490135),
  (15955, 0x1000400100030070030008002004601c50490134),
  (15965, 0x100040010003008002f008001f04601c40490133),
  (15975, 0x100040010003008002f008001f04601c20490132),
  (15985, 0x100040000003008002f008001f04601c10490131),
  (15995, 0x100040000003008002f008001f04501c00490130),
  (16005, 0x100040000003008002f008001f04601be0480130)] = true := by
  decide +kernel

private theorem c6_176 : run g6 6 cl6 16015 [(16015, 0x100040000003007002f008001f04501bd048012f),
  (16025, 0x100040000003008002e008001f04501bc047012e),
  (16035, 0x100040000003008002e008001f04401bb047012d),
  (16045, 0x100040000003008002e007001f04501b9047012c),
  (16055, 0x100040000003008002e007001f04501b8047012b),
  (16065, 0x100040000003008002e007001f04401b7047012a),
  (16075, 0x100040000003007002e008001e04501b50470129),
  (16085, 0x100040000003007002e008001e04401b40470128),
  (16095, 0x100040000003008002d008001e04401b30460128),
  (16105, 0x100040000003008002d008001e04301b20460127),
  (16115, 0x100040000003008002d008001e04401b00460126),
  (16125, 0x100040000003008002d008001e04301af0460125),
  (16135, 0x100040000003007002d007001e04301ae0460124),
  (16145, 0x100040000003007002d007001e04301ad0460123),
  (16155, 0x100040000003007002d007001e04301ab0460122),
  (16165, 0x100040000003007002d007001e04301aa0450121),
  (16175, 0x100040000003008002c008001d04201a90440121),
  (16185, 0x100040000003008002c008001d04201a80440120),
  (16195, 0x100040010002007002c008001d04201a7044011f),
  (16205, 0x100040010002007002c008001d04201a5044011e),
  (16215, 0x100040010002007002c007001d04201a4044011d),
  (16225, 0x100040010002007002c007001d04101a3044011c),
  (16235, 0x100040010002007002c007001d04101a2043011c),
  (16245, 0x100040010002008002b007001d04201a0043011b),
  (16255, 0x100040010002008002b007001d041019f043011a),
  (16265, 0x100040010002007002b007001d041019e0430119),
  (16275, 0x100040010002007002b007001d041019d0430118),
  (16285, 0x100040010002007002b008001c040019c0430117),
  (16295, 0x100040010002007002b008001c040019b0420117),
  (16305, 0x100040010002007002b007001c04001990420116),
  (16315, 0x100040010002008002a007001c04001980420115),
  (16325, 0x100040010002007002a007001c04001970420114),
  (16335, 0x100040010002007002a007001c03f01960420113),
  (16345, 0x40010002007002a007001c03f01950410113),
  (16355, 0x40010002007002a007001c03f01940410112),
  (16365, 0x40010002007002a007001c03f01920410111),
  (16375, 0x40010002007002a007001c03f01910410110),
  (16385, 0x40010002007002a007001c03f0190041010f),
  (16395, 0x400100020070029007001c03f018f040010f),
  (16405, 0x400100020070029007001b03e018e040010e)] = true := by
  decide +kernel

private theorem c6_177 : run g6 6 cl6 16415 [(16415, 0x400100020070029007001b03e018d040010d),
  (16425, 0x400100020070029007001b03e018c040010c),
  (16435, 0x400100020070029007001b03e018a040010b),
  (16445, 0x400100020070029007001b03e018903f010b),
  (16455, 0x400100020070029007001b03e0188040010a),
  (16465, 0x400100020060029007001b03d01870400109),
  (16475, 0x400100020070028007001b03d01860400108),
  (16485, 0x400100020070028007001b03d018503f0108),
  (16495, 0x400100020070028006001b03d018403f0107),
  (16505, 0x400100020070028006001b03c018303f0106),
  (16515, 0x400100020070028006001b03d018103f0105),
  (16525, 0x400100020070028007001a03d018003f0104),
  (16535, 0x400100020060028007001a03d017f03e0104),
  (16545, 0x400100020060028007001a03c017e03e0103),
  (16555, 0x400100020070027007001a03c017d03e0102),
  (16565, 0x400100020070027007001a03c017c03e0101),
  (16575, 0x1000300100020070027007001a03c017b03d0101),
  (16585, 0x1000300100020070027007001a03b017a03d0100),
  (16595, 0x1000300100020070027006001a03b017903e00ff),
  (16605, 0x1000300100020060027006001a03b017803e00fe),
  (16615, 0x1000300100020060027006001a03b017703d00fe),
  (16625, 0x1000300100020060027006001a03b017603d00fd),
  (16635, 0x1000300100020060027006001a03a017503d00fc),
  (16645, 0x1000300100020070026007001903a017403c00fc),
  (16655, 0x1000300100020070026007001903b017203c00fb),
  (16665, 0x1000300100020070026007001903b017103c00fa),
  (16675, 0x1000300100020060026007001903a017003c00f9),
  (16685, 0x1000300100020060026007001903a016f03b00f9),
  (16695, 0x1000300100020060026006001903a016e03c00f8),
  (16705, 0x1000300100020060026006001903a016d03c00f7),
  (16715, 0x1000300100020060026006001903a016c03b00f7),
  (16725, 0x1000300100020060026006001903a016b03b00f6),
  (16735, 0x10003001000200700250060019039016a03b00f5),
  (16745, 0x10003001000200700250060019039016903b00f4),
  (16755, 0x10003001000200600250060019039016803a00f4),
  (16765, 0x10003001000200600250060019039016703b00f3),
  (16775, 0x10003001000200600250060019039016603b00f2),
  (16785, 0x10003001000200600250070018039016503a00f2),
  (16795, 0x10003001000200600250070018038016403a00f1),
  (16805, 0x10003001000200600250060018038016303a00f0),
  (16815, 0x10003001000200600250060018038016203900f0)] = true := by
  decide +kernel

private theorem c6_178 : run g6 6 cl6 16825 [(16825, 0x10003001000200700240060018038016103900ef),
  (16835, 0x10003001000200600240060018038016003a00ee),
  (16845, 0x10003001000200600240060018038015f03a00ed),
  (16855, 0x10003001000200600240060018038015e03900ed),
  (16865, 0x10003001000200600240060018037015d03900ec),
  (16875, 0x10003001000200600240060018037015c03900eb),
  (16885, 0x10003001000200600240060018037015b03800eb),
  (16895, 0x10003001000200600240060018037015a03900ea),
  (16905, 0x10003001000200600240060018037015903900e9),
  (16915, 0x10003001000200600230060017037015803800e9),
  (16925, 0x10003000000200600230060017037015703800e8),
  (16935, 0x10003000000200600230060017037015603800e7),
  (16945, 0x10003000000200600230060017037015503700e7),
  (16955, 0x10003000000200600230060017036015403800e6),
  (16965, 0x10003000000200600230060017036015303800e5),
  (16975, 0x10003000000200600230060017035015303700e5),
  (16985, 0x10003000000200600230060017035015203700e4),
  (16995, 0x10003000000200500230060017035015103600e4),
  (17005, 0x10003000000200600220060017035015003700e3),
  (17015, 0x10003000000200600220060017035014f03700e2),
  (17025, 0x10003000000200600220060017035014e03600e2),
  (17035, 0x10003000000200600220050017035014d03600e1),
  (17045, 0x10003000000200600220050017035014c03700e0),
  (17055, 0x10003000000200600220050017035014b03600e0),
  (17065, 0x10003000000200600220060016035014a03600df),
  (17075, 0x10003000000200500220060016035014903600de),
  (17085, 0x10003000000200500220060016034014803500de),
  (17095, 0x3000000200500220060016034014703600dd),
  (17105, 0x3000000200600210060016034014603500dd),
  (17115, 0x3000000200600210060016033014603500dc),
  (17125, 0x3000000200600210060016033014503500db),
  (17135, 0x3000000200600210060016033014403500db),
  (17145, 0x3000000200600210060016033014303500da),
  (17155, 0x3000000200600210050016033014203500d9),
  (17165, 0x3000000200500210050016033014103400d9),
  (17175, 0x3000000200500210050016033014003500d8),
  (17185, 0x3000000200500210050016033013f03400d8),
  (17195, 0x3000000200500210050016033013e03400d7),
  (17205, 0x3000000200500210050016032013e03400d6),
  (17215, 0x3000000200600200060015032013d03400d6),
  (17225, 0x3000000200600200060015032013c03400d5),
  (17235, 0x3000000200600200060015032013b03300d5),
  (17245, 0x3000000200600200060015032013a03300d4)] = true := by
  decide +kernel

private theorem c6_179 : run g6 6 cl6 17255 [(17255, 0x3000000200500200060015032013903400d3),
  (17265, 0x3000000200500200060015032013803300d3),
  (17275, 0x3000000200500200050015032013703300d2),
  (17285, 0x3000000200500200050015031013703200d2),
  (17295, 0x3000000200500200050015031013603300d1),
  (17305, 0x3000000200500200050015031013503300d0),
  (17315, 0x30000002006001f0050015031013403200d0),
  (17325, 0x30000002006001f0050015031013303300cf),
  (17335, 0x30000002006001f0050015031013203200cf),
  (17345, 0x30000002005001f0050015031013103200ce),
  (17355, 0x30000002005001f0050015030013103100ce),
  (17365, 0x30000002005001f0050015030013003200cd),
  (17375, 0x30000002005001f0060014030012f03200cc),
  (17385, 0x30000002005001f0060014030012e03100cc),
  (17395, 0x30000002005001f0060014030012d03200cb),
  (17405, 0x30000002005001f0050014030012c03100cb),
  (17415, 0x30000002005001f0050014030012c03100ca),
  (17425, 0x30000002006001e0050014030012b03100ca),
  (17435, 0x30000002006001e0050014030012a03100c9),
  (17445, 0x30000002005001e0050014030012903100c8),
  (17455, 0x30000002005001e0050014030012803000c8),
  (17465, 0x30000002005001e005001402f012803100c7),
  (17475, 0x30000002005001e005001402f012703000c7),
  (17485, 0x30000002005001e005001402f012603000c6),
  (17495, 0x30000002005001e005001402f012503000c6),
  (17505, 0x30000002005001e005001402f012403000c5),
  (17515, 0x30000002005001e005001402e012402f00c5),
  (17525, 0x30000002005001e005001402e012303000c4),
  (17535, 0x30000002005001e005001402e012202f00c4),
  (17545, 0x30000002005001d005001302e012102f00c3),
  (17555, 0x100020010001005001d005001302f012003000c2),
  (17565, 0x100020010001005001d005001302e012002f00c2),
  (17575, 0x100020010001005001d005001302e011f02f00c1),
  (17585, 0x100020010001005001d005001302e011e02f00c1),
  (17595, 0x100020010001005001d005001302e011d02f00c0),
  (17605, 0x100020010001005001d005001302e011c02e00c0),
  (17615, 0x100020010001005001d005001302d011c02f00bf),
  (17625, 0x100020010001005001d005001302d011b02e00bf),
  (17635, 0x100020010001005001d005001302d011a02e00be),
  (17645, 0x100020010001004001d005001302d011902e00be),
  (17655, 0x100020010001004001d005001302d011902e00bd),
  (17665, 0x100020010001005001c005001302d011802e00bd),
  (17675, 0x100020010001005001c005001302d011702e00bc),
  (17685, 0x100020010001005001c005001302d011602d00bc),
  (17695, 0x100020010001005001c004001302c011602e00bb)] = true := by
  decide +kernel

private theorem c6_180 : run g6 6 cl6 17705 [(17705, 0x100020010001005001c004001302c011502d00bb),
  (17715, 0x100020010001005001c004001302c011402d00ba),
  (17725, 0x100020010001005001c004001302d011302d00ba),
  (17735, 0x100020010001005001c005001202c011302d00b9),
  (17745, 0x100020010001005001c005001202c011202c00b9),
  (17755, 0x100020010001004001c005001202c011102d00b8),
  (17765, 0x100020010001004001c005001202c011002d00b7),
  (17775, 0x100020010001004001c005001202b011002d00b7),
  (17785, 0x100020010001005001b005001202b010f02d00b6),
  (17795, 0x100020010001005001b005001202c010e02c00b6),
  (17805, 0x100020010001005001b005001202c010d02d00b5),
  (17815, 0x100020010001005001b005001202b010d02c00b5),
  (17825, 0x100020010001005001b005001202b010c02b00b5),
  (17835, 0x100020010001005001b005001202b010b02c00b4),
  (17845, 0x100020010001005001b004001202a010b02b00b4),
  (17855, 0x100020010001005001b004001202b010a02c00b3),
  (17865, 0x100020010001004001b004001202b010902b00b3),
  (17875, 0x100020010001004001b004001202b010802b00b2),
  (17885, 0x100020010001004001b004001202a010802b00b2),
  (17895, 0x100020010001004001b004001202a010702b00b1),
  (17905, 0x100020010001004001b004001202a010602b00b1),
  (17915, 0x100020010001004001b004001202a010602b00b0),
  (17925, 0x100020010001005001a005001102a010502a00b0),
  (17935, 0x100020010001005001a005001102a010402b00af),
  (17945, 0x100020010001005001a005001102a010302a00af),
  (17955, 0x100020010001005001a0050011029010302b00ae),
  (17965, 0x100020010001005001a005001102a010202a00ae),
  (17975, 0x100020010001004001a005001102a010102b00ad),
  (17985, 0x100020010001004001a0050011029010102a00ad),
  (17995, 0x100020010001004001a0050011029010002a00ac),
  (18005, 0x100020010001004001a004001102900ff02a00ac),
  (18015, 0x100020010001004001a004001102900ff02a00ab),
  (18025, 0x100020010001004001a004001102900fe02a00ab),
  (18035, 0x100020010001004001a004001102900fd02a00aa),
  (18045, 0x100020010001004001a004001102800fd02a00aa),
  (18055, 0x1000200100010050019004001102900fc02900aa),
  (18065, 0x1000200100010050019004001102900fb02900a9),
  (18075, 0x1000200100010050019004001102800fb02900a9),
  (18085, 0x1000200100010050019004001102800fa02900a8),
  (18095, 0x1000200100010040019004001102800f902900a8),
  (18105, 0x200100010040019004001102800f902900a7),
  (18115, 0x200100010040019004001102800f802900a7),
  (18125, 0x200100010040019004001102800f702900a6),
  (18135, 0x200100010040019005001002700f702800a6),
  (18145, 0x200100010040019005001002800f602900a5),
  (18155, 0x200100010040019005001002800f502800a5)] = true := by
  decide +kernel

private theorem c6_181 : run g6 6 cl6 18165 [(18165, 0x200100010040019005001002700f502800a5),
  (18175, 0x200100010040019004001002700f402800a4),
  (18185, 0x200100010040019004001002800f302800a4),
  (18195, 0x200100010050018004001002700f302800a3),
  (18205, 0x200100010050018004001002700f202800a3),
  (18215, 0x200100010040018004001002700f102800a2),
  (18225, 0x200100010040018004001002700f102800a2),
  (18235, 0x200100010040018004001002700f002700a2),
  (18245, 0x200100010040018004001002600f002700a1),
  (18255, 0x200100010040018004001002600ef02700a1),
  (18265, 0x200100010040018004001002700ee02700a0),
  (18275, 0x200100010040018004001002600ee02700a0),
  (18285, 0x200100010040018004001002600ed027009f),
  (18295, 0x200100010040018004001002700ec027009f),
  (18305, 0x200100010040018004001002600ec026009f),
  (18315, 0x200100010040018004001002600eb027009e),
  (18325, 0x200100010040018004001002500eb026009e),
  (18335, 0x200100010040018004001002600ea027009d),
  (18345, 0x200100010040017004001002600e9026009d),
  (18355, 0x200000010040017004000f02500e9027009c),
  (18365, 0x200000010040017004000f02600e8026009c),
  (18375, 0x200000010040017004000f02600e7026009c),
  (18385, 0x200000010040017004000f02500e7026009b),
  (18395, 0x200000010040017004000f02500e6026009b),
  (18405, 0x200000010040017004000f02500e6026009a),
  (18415, 0x200000010040017004000f02500e5026009a),
  (18425, 0x200000010040017004000f02500e4025009a),
  (18435, 0x200000010040017004000f02500e40260099),
  (18445, 0x200000010040017004000f02500e30250099),
  (18455, 0x200000010040017004000f02400e30260098),
  (18465, 0x200000010040017004000f02500e20250098),
  (18475, 0x200000010040017004000f02500e10260097),
  (18485, 0x200000010030017004000f02400e10250097),
  (18495, 0x200000010030017004000f02500e00250097),
  (18505, 0x200000010040016004000f02400e00250096),
  (18515, 0x200000010040016004000f02400df0250096),
  (18525, 0x200000010040016004000f02500de0250095),
  (18535, 0x200000010040016004000f02400de0250095),
  (18545, 0x200000010040016003000f02400dd0240095),
  (18555, 0x200000010040016003000f02400dd0250094),
  (18565, 0x200000010040016003000f02400dc0240094),
  (18575, 0x200000010040016003000f02300dc0240094),
  (18585, 0x200000010040016003000f02400db0240093),
  (18595, 0x200000010040016004000e02400da0240093),
  (18605, 0x200000010040016004000e02300da0240092),
  (18615, 0x200000010040016004000e02400d90240092),
  (18625, 0x200000010030016004000e02300d90230092),
  (18635, 0x200000010030016004000e02300d80240091)] = true := by
  decide +kernel

private theorem c6_182 : run g6 6 cl6 18645 [(18645, 0x200000010030016004000e02300d80230091),
  (18655, 0x200000010030016004000e02300d70240090),
  (18665, 0x200000010030016004000e02200d70230090),
  (18675, 0x200000010040015004000e02300d60230090),
  (18685, 0x200000010040015004000e02300d5023008f),
  (18695, 0x200000010040015004000e02200d5023008f),
  (18705, 0x200000010040015004000e02300d4023008f),
  (18715, 0x200000010040015004000e02200d4023008e),
  (18725, 0x200000010040015004000e02200d3023008e),
  (18735, 0x200000010040015004000e02200d3023008d),
  (18745, 0x200000010040015003000e02200d2023008d),
  (18755, 0x200000010040015003000e02200d2022008d),
  (18765, 0x200000010030015003000e02200d1023008c),
  (18775, 0x200000010030015003000e02200d0022008c),
  (18785, 0x200000010030015003000e02200d0022008c),
  (18795, 0x200000010030015003000e02200cf022008b),
  (18805, 0x200000010030015003000e02100cf022008b),
  (18815, 0x200000010030015003000e02200ce022008b),
  (18825, 0x200000010030015003000e02100ce022008a),
  (18835, 0x200000010030015003000e02200cd022008a),
  (18845, 0x200000010040014003000e02100cd0220089),
  (18855, 0x200000010040014004000d02100cc0220089),
  (18865, 0x200000010040014004000d02100cc0210089),
  (18875, 0x200000010040014004000d02100cb0220088),
  (18885, 0x200000010040014004000d02100cb0210088),
  (18895, 0x200000010040014004000d02100ca0210088),
  (18905, 0x200000010040014004000d02000ca0220087),
  (18915, 0x200000010040014004000d02100c90210087),
  (18925, 0x200000010030014004000d02000c90210087),
  (18935, 0x200000010030014004000d02100c80210086),
  (18945, 0x200000010030014004000d02000c80210086),
  (18955, 0x200000010030014003000d02000c70200086),
  (18965, 0x200000010030014003000d02100c60210085),
  (18975, 0x200000010030014003000d02000c60210085),
  (18985, 0x200000010030014003000d02100c50200085),
  (18995, 0x200000010030014003000d02000c50210084),
  (19005, 0x200000010030014003000d02000c40200084),
  (19015, 0x200000010030014003000d02000c40210083),
  (19025, 0x200000010030014003000d02000c30200083),
  (19035, 0x200000010040013003000d02000c30200083),
  (19045, 0x1000100000010040013003000d02000c20210082),
  (19055, 0x1000100000010040013003000d02000c20200082),
  (19065, 0x1000100000010040013003000d02000c10200082),
  (19075, 0x1000100000010040013003000d01f00c10200081),
  (19085, 0x1000100000010030013003000d02000c00200081),
  (19095, 0x1000100000010030013003000d01f00c00200081),
  (19105, 0x1000100000010030013003000d02000bf0200080),
  (19115, 0x1000100000010030013003000d01f00bf0200080),
  (19125, 0x1000100000010030013003000d01f00bf01f0080),
  (19135, 0x1000100000010030013004000c01f00be020007f)] = true := by
  decide +kernel

private theorem c6_183 : run g6 6 cl6 19145 [(19145, 0x1000100000010030013004000c01e00be01f007f),
  (19155, 0x1000100000010030013004000c01f00bd01f007f),
  (19165, 0x1000100000010030013004000c01e00bd020007e),
  (19175, 0x1000100000010030013004000c01f00bc01f007e),
  (19185, 0x1000100000010030013004000c01e00bc01f007e),
  (19195, 0x1000100000010030013003000c01f00bb01e007e),
  (19205, 0x1000100000010030013003000c01e00bb01f007d),
  (19215, 0x1000100000010030013003000c01f00ba01f007d),
  (19225, 0x1000100000010040012003000c01e00ba01e007d),
  (19235, 0x1000100000010040012003000c01e00b901f007c),
  (19245, 0x1000100000010040012003000c01e00b901e007c),
  (19255, 0x1000100000010030012003000c01e00b801e007c),
  (19265, 0x1000100000010030012003000c01e00b801f007b),
  (19275, 0x1000100000010030012003000c01e00b701e007b),
  (19285, 0x1000100000010030012003000c01e00b701e007b),
  (19295, 0x1000100000010030012003000c01e00b601f007a),
  (19305, 0x1000100000010030012003000c01e00b601e007a),
  (19315, 0x1000100000010030012003000c01d00b601e007a),
  (19325, 0x1000100000010030012003000c01e00b501e0079),
  (19335, 0x1000100000010030012003000c01d00b501e0079),
  (19345, 0x1000100000010030012003000c01e00b401e0079),
  (19355, 0x1000100000010030012003000c01d00b401e0078),
  (19365, 0x1000100000010030012003000c01e00b301e0078),
  (19375, 0x1000100000010030012003000c01d00b301d0078),
  (19385, 0x1000100000010030012003000c01d00b201d0078),
  (19395, 0x1000100000010030012003000c01d00b201e0077),
  (19405, 0x1000100000010030012003000c01d00b101d0077),
  (19415, 0x1000100000010030012003000c01d00b101d0077),
  (19425, 0x1000100000010030012003000c01c00b101e0076),
  (19435, 0x1000100000010030011003000c01d00b001d0076),
  (19445, 0x1000100000010030011003000b01c00b001d0076),
  (19455, 0x1000100000010030011003000b01d00af01d0075),
  (19465, 0x1000100000010030011003000b01c00af01d0075),
  (19475, 0x1000100000010030011003000b01d00ae01d0075),
  (19485, 0x1000100000010030011003000b01c00ae01c0075),
  (19495, 0x1000100000010030011003000b01d00ad01d0074),
  (19505, 0x1000100000010030011003000b01c00ad01d0074),
  (19515, 0x1000100000010030011003000b01c00ad01c0074),
  (19525, 0x1000100000010030011003000b01c00ac01d0073),
  (19535, 0x1000100000010030011003000b01c00ac01d0073),
  (19545, 0x1000100000010030011003000b01c00ab01c0073),
  (19555, 0x1000100000010030011003000b01c00ab01c0073),
  (19565, 0x1000100000010030011003000b01c00aa01c0072),
  (19575, 0x1000100000010030011003000b01c00aa01c0072),
  (19585, 0x1000100000010030011003000b01b00aa01c0072),
  (19595, 0x1000100000010030011003000b01c00a901c0071),
  (19605, 0x1000100000010030011003000b01b00a901c0071),
  (19615, 0x1000100000010030011003000b01c00a801c0071),
  (19625, 0x1000100000010020011003000b01b00a801b0071),
  (19635, 0x100000010020011003000b01b00a801c0070),
  (19645, 0x100000010020011003000b01b00a701c0070)] = true := by
  decide +kernel

private theorem c6_184 : run g6 6 cl6 19655 [(19655, 0x100000010020011003000b01b00a701b0070),
  (19665, 0x100000010030010003000b01b00a601c006f),
  (19675, 0x100000010030010003000b01b00a601c006f),
  (19685, 0x100000010030010003000b01b00a501b006f),
  (19695, 0x100000010030010003000b01b00a501b006f),
  (19705, 0x100000010030010003000b01b00a501c006e),
  (19715, 0x100000010030010002000b01b00a401b006e),
  (19725, 0x100000010030010002000b01b00a401b006e),
  (19735, 0x100000010030010002000b01b00a301c006d),
  (19745, 0x100000010030010002000b01b00a301b006d),
  (19755, 0x100000010030010002000b01a00a301b006d),
  (19765, 0x100000010030010002000b01b00a201a006d),
  (19775, 0x100000010030010002000b01a00a201b006c),
  (19785, 0x100000010030010003000a01b00a101b006c),
  (19795, 0x100000010030010003000a01a00a101a006c),
  (19805, 0x100000010030010003000a01a00a101a006c),
  (19815, 0x100000010030010003000a01a00a001b006b),
  (19825, 0x100000010030010003000a01a00a001a006b),
  (19835, 0x100000010020010003000a01a009f01a006b),
  (19845, 0x100000010020010003000a01a009f01b006a),
  (19855, 0x100000010020010003000a01a009f01a006a),
  (19865, 0x100000010020010003000a01a009e01a006a),
  (19875, 0x100000010020010003000a01a009e01a006a),
  (19885, 0x100000010020010003000a01a009d01b0069),
  (19895, 0x100000010020010003000a01a009d01a0069),
  (19905, 0x10000001003000f003000a019009d01a0069),
  (19915, 0x10000001003000f003000a01a009c01a0069),
  (19925, 0x10000001003000f003000a019009c01a0068),
  (19935, 0x10000001003000f003000a019009c01a0068),
  (19945, 0x10000001003000f003000a01a009b01a0068),
  (19955, 0x10000001003000f003000a019009b0190068),
  (19965, 0x10000001003000f003000a01a009a01a0067),
  (19975, 0x10000001003000f003000a019009a01a0067),
  (19985, 0x10000001003000f003000a019009a0190067),
  (19995, 0x10000001003000f003000a01900990190067),
  (20005, 0x10000001003000f002000a019009901a0066),
  (20015, 0x10000001003000f002000a01900980190066),
  (20025, 0x10000001003000f002000a01900980190066),
  (20035, 0x10000001003000f002000a01900980190066),
  (20045, 0x10000001002000f002000a01900970190065),
  (20055, 0x10000001002000f002000a01900970190065),
  (20065, 0x10000001002000f002000a01800970190065),
  (20075, 0x10000001002000f002000a01900960180065),
  (20085, 0x10000001002000f002000a01800960190064),
  (20095, 0x10000001002000f002000a01800960190064),
  (20105, 0x10000001002000f002000a01900950190064),
  (20115, 0x10000001002000f002000a01800950180064),
  (20125, 0x10000001002000f002000a01900940190063),
  (20135, 0x10000001002000f002000a01800940190063),
  (20145, 0x10000001002000f002000a01800940180063),
  (20155, 0x10000001002000f002000a01900930180063),
  (20165, 0x10010000003000e003000901800930190062),
  (20175, 0x10010000003000e003000901800930180062)] = true := by
  decide +kernel

private theorem c6_185 : run g6 6 cl6 20185 [(20185, 0x10010000003000e003000901800920180062),
  (20195, 0x10010000003000e003000901800920180062),
  (20205, 0x10010000003000e003000901700920190061),
  (20215, 0x10010000003000e003000901800910180061),
  (20225, 0x10010000003000e003000901800910180061),
  (20235, 0x10010000003000e003000901800900180061),
  (20245, 0x10010000003000e003000901800900180060),
  (20255, 0x10010000003000e003000901700900180060),
  (20265, 0x10010000003000e0030009018008f0180060),
  (20275, 0x10010000002000e0030009018008f0170060),
  (20285, 0x10010000002000e0030009017008f0170060),
  (20295, 0x10010000002000e0030009018008e018005f),
  (20305, 0x10010000002000e0030009017008e018005f),
  (20315, 0x10010000002000e0030009017008e017005f),
  (20325, 0x10010000002000e0020009018008d017005f),
  (20335, 0x10010000002000e0020009017008d018005e),
  (20345, 0x10010000002000e0020009017008d017005e),
  (20355, 0x10010000002000e0020009017008c017005e),
  (20365, 0x10010000002000e0020009017008c017005e),
  (20375, 0x10010000002000e0020009017008c018005d),
  (20385, 0x10010000002000e0020009017008b017005d),
  (20395, 0x10010000002000e0020009017008b017005d),
  (20405, 0x10010000002000e0020009016008b017005d),
  (20415, 0x10010000002000e0020009017008a016005d),
  (20425, 0x10010000002000e0020009017008a017005c),
  (20435, 0x10010000002000e0020009016008a017005c),
  (20445, 0x10010000003000d00200090170089017005c),
  (20455, 0x10010000003000d00200090170089016005c),
  (20465, 0x10010000003000d00200090160089017005b),
  (20475, 0x10010000003000d00200090170088017005b),
  (20485, 0x10010000003000d00200090160088017005b),
  (20495, 0x10010000003000d00200090160088016005b),
  (20505, 0x10010000003000d00200090170087016005b),
  (20515, 0x10010000003000d00200090160087017005a),
  (20525, 0x10010000002000d00200090160087016005a),
  (20535, 0x10010000002000d00200090160086016005a),
  (20545, 0x10010000002000d00200090160086016005a),
  (20555, 0x10010000002000d002000901600860170059),
  (20565, 0x10010000002000d002000901600850160059),
  (20575, 0x10010000002000d002000901600850160059),
  (20585, 0x10010000002000d002000901600850160059),
  (20595, 0x10010000002000d003000801600840160059),
  (20605, 0x10010000002000d003000801600840160058),
  (20615, 0x10010000002000d003000801600840160058),
  (20625, 0x10010000002000d003000801500840160058),
  (20635, 0x10010000002000d003000801600830160058),
  (20645, 0x10010000002000d003000801500830150058),
  (20655, 0x10010000002000d003000801500830160057),
  (20665, 0x10010000002000d003000801600820160057),
  (20675, 0x10010000002000d003000801500820150057),
  (20685, 0x10010000002000d002000801500820150057),
  (20695, 0x10010000002000d002000801600810160056),
  (20705, 0x10010000002000d002000801500810160056),
  (20715, 0x10010000002000d002000801500810150056)] = true := by
  decide +kernel

private theorem c6_186 : run g6 6 cl6 20725 [(20725, 0x10010000002000d002000801600800150056),
  (20735, 0x10010000002000d002000801500800150056),
  (20745, 0x10010000003000c002000801500800160055),
  (20755, 0x10010000003000c002000801500800150055),
  (20765, 0x10010000003000c0020008015007f0150055),
  (20775, 0x10010000003000c0020008015007f0150055),
  (20785, 0x10010000003000c0020008014007f0150055),
  (20795, 0x10010000002000c0020008015007e0150054),
  (20805, 0x10010000002000c0020008015007e0150054),
  (20815, 0x10010000002000c0020008014007e0150054),
  (20825, 0x10010000002000c0020008015007d0150054),
  (20835, 0x10010000002000c0020008015007d0140054),
  (20845, 0x10010000002000c0020008014007d0150053),
  (20855, 0x10010000002000c0020008014007d0150053),
  (20865, 0x10010000002000c0020008015007c0150053),
  (20875, 0x10010000002000c0020008014007c0140053),
  (20885, 0x10010000002000c0020008014007c0140053),
  (20895, 0x10010000002000c0020008015007b0150052),
  (20905, 0x10010000002000c0020008014007b0150052),
  (20915, 0x10010000002000c0020008014007b0140052),
  (20925, 0x10010000002000c0020008015007a0140052),
  (20935, 0x10010000002000c0020008014007a0140052),
  (20945, 0x10010000002000c0020008014007a0150051),
  (20955, 0x10010000002000c0020008014007a0140051),
  (20965, 0x10010000002000c002000801400790140051),
  (20975, 0x10010000002000c002000801400790140051),
  (20985, 0x10010000002000c002000801400790140051),
  (20995, 0x10010000002000c002000801400780150050),
  (21005, 0x10010000002000c002000801400780140050),
  (21015, 0x10010000002000c002000801400780140050),
  (21025, 0x10010000002000c002000801300780140050),
  (21035, 0x10010000002000c002000801400770140050),
  (21045, 0x10010000002000c002000801400770130050),
  (21055, 0x10010000002000c00200080130077014004f),
  (21065, 0x10010000002000c00200080130077014004f),
  (21075, 0x10010000002000c00200080140076014004f),
  (21085, 0x10000000002000b00200070130076013004f),
  (21095, 0x10000000002000b00200070130076013004f),
  (21105, 0x10000000002000b00200070140075014004e),
  (21115, 0x10000000002000b00200070130075014004e),
  (21125, 0x10000000002000b00200070130075013004e),
  (21135, 0x10000000002000b00200070130075013004e),
  (21145, 0x10000000002000b00200070130074013004e),
  (21155, 0x10000000002000b00200070130074013004e),
  (21165, 0x10000000002000b00200070130074014004d),
  (21175, 0x10000000002000b00200070140073013004d),
  (21185, 0x10000000002000b00200070130073013004d),
  (21195, 0x10000000002000b00200070130073013004d),
  (21205, 0x10000000002000b00200070130073013004d),
  (21215, 0x10000000002000b00200070130072013004c),
  (21225, 0x10000000002000b00200070130072013004c),
  (21235, 0x10000000002000b00200070130072013004c),
  (21245, 0x10000000002000b00200070120072013004c),
  (21255, 0x10000000002000b00200070130071013004c),
  (21265, 0x10000000002000b00200070130071012004c),
  (21275, 0x10000000002000b00200070120071013004b)] = true := by
  decide +kernel

private theorem c6_187 : run g6 6 cl6 21285 [(21285, 0x10000000002000b00200070120071013004b),
  (21295, 0x10000000002000b00200070130070013004b),
  (21305, 0x10000000002000b00200070130070012004b),
  (21315, 0x10000000002000b00200070120070012004b),
  (21325, 0x10000000002000b00200070120070013004a),
  (21335, 0x10000000002000b0020007013006f013004a),
  (21345, 0x10000000002000b0020007012006f013004a),
  (21355, 0x10000000002000b0020007012006f012004a),
  (21365, 0x10000000002000b0020007013006e012004a),
  (21375, 0x10000000002000b0020007012006e012004a),
  (21385, 0x10000000002000b0020007012006e0130049),
  (21395, 0x10000000001000b0020007012006e0130049),
  (21405, 0x10000000001000b0020007013006d0120049),
  (21415, 0x10000000001000b0020007012006d0120049),
  (21425, 0x10000000001000b0020007012006d0120049),
  (21435, 0x10000000001000b0020007012006d0120049),
  (21445, 0x10000000001000b0020007012006c0120048),
  (21455, 0x10000000002000a0020007012006c0120048),
  (21465, 0x10000000002000a0020007012006c0120048),
  (21475, 0x10000000002000a0020007012006c0120048),
  (21485, 0x10000000002000a0020007012006b0120048),
  (21495, 0x10000000002000a0020007012006b0110048),
  (21505, 0x10000000002000a0020007012006b0120047),
  (21515, 0x10000000002000a0020007011006b0120047),
  (21525, 0x10000000002000a0020007012006a0120047),
  (21535, 0x10000000002000a0010007012006a0120047),
  (21545, 0x10000000002000a0010007012006a0110047),
  (21555, 0x10000000002000a0010007011006a0110047),
  (21565, 0x10000000002000a0010007011006a0120046),
  (21575, 0x10000000002000a001000701200690120046),
  (21585, 0x10000000002000a001000701100690120046),
  (21595, 0x10000000002000a001000701100690110046),
  (21605, 0x10000000002000a001000701100690110046),
  (21615, 0x10000000002000a001000701200680110046),
  (21625, 0x10000000002000a001000701100680120045),
  (21635, 0x10000000002000a001000701100680120045),
  (21645, 0x10000000002000a001000701100680110045),
  (21655, 0x10000000002000a002000601100670110045),
  (21665, 0x10000000002000a002000601100670110045),
  (21675, 0x10000000002000a002000601100670110045),
  (21685, 0x10000000002000a002000601100670110045),
  (21695, 0x10000000002000a002000601100660110044),
  (21705, 0x10000000002000a002000601100660110044),
  (21715, 0x10000000002000a002000601100660110044),
  (21725, 0x10000000002000a002000601100660110044),
  (21735, 0x10000000002000a002000601100650110044),
  (21745, 0x10000000001000a002000601100650100044),
  (21755, 0x10000000001000a002000601100650110043),
  (21765, 0x10000000001000a002000601000650110043),
  (21775, 0x10000000001000a002000601000650110043),
  (21785, 0x10000000001000a002000601100640110043),
  (21795, 0x10000000001000a002000601100640100043),
  (21805, 0x10000000001000a002000601000640100043),
  (21815, 0x10000000001000a002000601000640110042),
  (21825, 0x10000000001000a002000601100630110042),
  (21835, 0x10000000001000a002000601100630110042)] = true := by
  decide +kernel

private theorem c6_188 : run g6 6 cl6 21845 [(21845, 0x10000000001000a002000601000630110042),
  (21855, 0x10000000001000a002000601000630100042),
  (21865, 0x100000000020009002000601000630100042),
  (21875, 0x1000000000000020009002000601100620100042),
  (21885, 0x1000000000000020009002000601000620110041),
  (21895, 0x1000000000000020009002000601000620110041),
  (21905, 0x1000000000000020009002000601000620100041),
  (21915, 0x1000000000000020009002000601100610100041),
  (21925, 0x1000000000000020009002000601000610100041),
  (21935, 0x1000000000000020009002000601000610100041),
  (21945, 0x1000000000000020009002000601000610100041),
  (21955, 0x1000000000000020009002000601000610100040),
  (21965, 0x1000000000000020009002000601000600100040),
  (21975, 0x1000000000000020009002000601000600100040),
  (21985, 0x1000000000000020009002000601000600100040),
  (21995, 0x1000000000000020009002000601000600100040),
  (22005, 0x10000000000000200090020006010005f0100040),
  (22015, 0x10000000000000200090020006010005f00f0040),
  (22025, 0x10000000000000200090020006010005f010003f),
  (22035, 0x10000000000000200090020006010005f010003f),
  (22045, 0x1000000000000020009001000600f005f010003f),
  (22055, 0x10000000000000200090010006010005e010003f),
  (22065, 0x10000000000000200090010006010005e010003f),
  (22075, 0x10000000000000200090010006010005e00f003f),
  (22085, 0x1000000000000020009001000600f005e00f003f),
  (22095, 0x1000000000000020009001000600f005e010003e),
  (22105, 0x10000000000000200090010006010005d010003e),
  (22115, 0x10000000000000200090010006010005d010003e),
  (22125, 0x1000000000000010009001000600f005d00f003e),
  (22135, 0x1000000000000010009001000600f005d00f003e),
  (22145, 0x10000000000000100090010006010005c00f003e),
  (22155, 0x10000000000000100090010006010005c00f003e),
  (22165, 0x1000000000000010009001000600f005c010003d),
  (22175, 0x1000000000000010009001000600f005c010003d),
  (22185, 0x1000000000000010009001000600f005c00f003d),
  (22195, 0x10000000000000100090010006010005b00f003d),
  (22205, 0x1000000000000010009001000600f005b00f003d),
  (22215, 0x1000000000000010009001000600f005b00f003d),
  (22225, 0x1000000000000010009001000600f005b00f003d),
  (22235, 0x1000000000000010009001000600f005b010003c),
  (22245, 0x1000000000000010009001000600f005a00f003c),
  (22255, 0x1000000000000010009001000600f005a00f003c),
  (22265, 0x1000000000000010009001000600f005a00f003c),
  (22275, 0x1000000000000010009001000600f005a00f003c),
  (22285, 0x1000000000000010009001000600e005a00f003c),
  (22295, 0x1000000000000010009001000600f005900f003c),
  (22305, 0x1000000000000010009001000600f005900e003c),
  (22315, 0x1000000000000010009001000600f005900f003b),
  (22325, 0x1000000000000010009001000600f005900f003b),
  (22335, 0x1000000000000020008002000500e005900f003b),
  (22345, 0x1000000000000020008002000500f005800f003b),
  (22355, 0x1000000000000020008002000500f005800f003b),
  (22365, 0x1000000000000020008002000500f005800e003b),
  (22375, 0x1000000000000020008002000500e005800e003b),
  (22385, 0x1000000000000020008002000500e005800f003a),
  (22395, 0x1000000000000020008002000500f005700f003a)] = true := by
  decide +kernel

private theorem c6_189 : run g6 6 cl6 22405 [(22405, 0x1000000000000020008002000500f005700f003a),
  (22415, 0x1000000000000020008002000500f005700f003a),
  (22425, 0x1000000000000020008002000500e005700e003a),
  (22435, 0x1000000000000020008002000500e005700e003a),
  (22445, 0x1000000000000020008002000500e005700e003a),
  (22455, 0x1000000000000020008002000500f005600e003a),
  (22465, 0x1000000000000020008002000500e005600f0039),
  (22475, 0x1000000000000020008002000500e005600f0039),
  (22485, 0x1000000000000020008002000500e005600e0039),
  (22495, 0x1000000000000020008002000500e005600e0039),
  (22505, 0x1000000000000020008002000500f005500e0039),
  (22515, 0x1000000000000020008002000500e005500e0039),
  (22525, 0x1000000000000020008002000500e005500e0039),
  (22535, 0x1000000000000020008002000500e005500e0039),
  (22545, 0x1000000000000020008002000500e005500f0038),
  (22555, 0x10008002000500e005400e0038),
  (22565, 0x10008002000500e005400e0038),
  (22575, 0x10008002000500e005400e0038),
  (22585, 0x10008002000500e005400e0038),
  (22595, 0x10008002000500e005400e0038),
  (22605, 0x10008002000500e005300e0038),
  (22615, 0x10008002000500e005300d0038),
  (22625, 0x10008002000500e005300e0037),
  (22635, 0x10008002000500e005300e0037),
  (22645, 0x10008001000500e005300e0037),
  (22655, 0x10008001000500d005300e0037),
  (22665, 0x10008001000500e005200e0037),
  (22675, 0x10008001000500e005200e0037),
  (22685, 0x10008001000500e005200d0037),
  (22695, 0x10008001000500d005200d0037),
  (22705, 0x10008001000500d005200e0036),
  (22715, 0x10008001000500d005200e0036),
  (22725, 0x10008001000500e005100e0036),
  (22735, 0x10008001000500e005100e0036),
  (22745, 0x10008001000500d005100d0036),
  (22755, 0x10008001000500d005100d0036),
  (22765, 0x10008001000500d005100d0036),
  (22775, 0x10008001000500e005000d0036),
  (22785, 0x10008001000500e005000e0035),
  (22795, 0x10008001000500d005000e0035),
  (22805, 0x10008001000500d005000e0035),
  (22815, 0x10008001000500d005000d0035),
  (22825, 0x10008001000500d005000d0035),
  (22835, 0x10008001000500e004f00d0035),
  (22845, 0x10008001000500d004f00d0035),
  (22855, 0x10008001000500d004f00d0035),
  (22865, 0x20007001000500d004f00d0035),
  (22875, 0x20007001000500d004f00e0034),
  (22885, 0x20007001000500d004f00d0034),
  (22895, 0x20007001000500d004e00d0034),
  (22905, 0x20007001000500d004e00d0034),
  (22915, 0x20007001000500d004e00d0034),
  (22925, 0x20007001000500d004e00d0034),
  (22935, 0x20007001000500d004e00d0034),
  (22945, 0x20007001000500c004e00d0034),
  (22955, 0x20007001000500d004d00c0034),
  (22965, 0x20007001000500d004d00d0033),
  (22975, 0x20007001000500d004d00d0033)] = true := by
  decide +kernel

private theorem c6_190 : run g6 6 cl6 22985 [(22985, 0x20007001000500d004d00d0033),
  (22995, 0x20007001000500c004d00d0033),
  (23005, 0x20007001000500c004d00d0033),
  (23015, 0x20007001000500d004c00d0033),
  (23025, 0x20007001000500d004c00c0033),
  (23035, 0x10007001000500d004c00c0033),
  (23045, 0x10007001000500c004c00c0033),
  (23055, 0x10007001000500c004c00d0032),
  (23065, 0x10007001000500c004c00d0032),
  (23075, 0x10007001000500d004b00d0032),
  (23085, 0x10007001000500d004b00d0032),
  (23095, 0x10007001000500d004b00d0032),
  (23105, 0x10007001000500c004b00c0032),
  (23115, 0x10007001000500c004b00c0032),
  (23125, 0x10007001000500c004b00c0032),
  (23135, 0x10007001000500d004a00c0032),
  (23145, 0x10007001000500d004a00d0031),
  (23155, 0x10007001000500c004a00d0031),
  (23165, 0x10007002000400c004a00d0031),
  (23175, 0x10007002000400c004a00c0031),
  (23185, 0x10007002000400c004a00c0031),
  (23195, 0x10007002000400d004900c0031),
  (23205, 0x10007002000400c004900c0031),
  (23215, 0x10007002000400c004900c0031),
  (23225, 0x10007002000400c004900c0031),
  (23235, 0x10007002000400c004900d0030),
  (23245, 0x10007002000400c004900d0030),
  (23255, 0x10007002000400d004800c0030),
  (23265, 0x10007002000400c004800c0030),
  (23275, 0x10007002000400c004800c0030),
  (23285, 0x10007002000400c004800c0030),
  (23295, 0x10007002000400c004800c0030),
  (23305, 0x10007002000400c004800c0030),
  (23315, 0x10007002000400b004800c0030),
  (23325, 0x10007002000400c004700b0030),
  (23335, 0x10007002000400c004700c002f),
  (23345, 0x10007002000400c004700c002f),
  (23355, 0x10007001000400c004700c002f),
  (23365, 0x10007001000400c004700c002f),
  (23375, 0x10007001000400b004700c002f),
  (23385, 0x10007001000400b004700c002f),
  (23395, 0x10007001000400c004600c002f),
  (23405, 0x10007001000400c004600b002f),
  (23415, 0x10007001000400c004600b002f),
  (23425, 0x10007001000400c004600b002f),
  (23435, 0x10007001000400b004600c002e),
  (23445, 0x10007001000400b004600c002e),
  (23455, 0x10007001000400c004500c002e),
  (23465, 0x10007001000400c004500c002e),
  (23475, 0x10007001000400c004500c002e),
  (23485, 0x20006001000400c004500b002e),
  (23495, 0x20006001000400b004500b002e),
  (23505, 0x20006001000400b004500b002e),
  (23515, 0x20006001000400b004500b002e),
  (23525, 0x20006001000400c004400b002e),
  (23535, 0x20006001000400c004400c002d),
  (23545, 0x20006001000400b004400c002d),
  (23555, 0x20006001000400b004400c002d),
  (23565, 0x20006001000400b004400c002d),
  (23575, 0x20006001000400b004400b002d)] = true := by
  decide +kernel

private theorem c6_191 : run g6 6 cl6 23585 [(23585, 0x10006001000400b004400b002d),
  (23595, 0x10006001000400c004300b002d),
  (23605, 0x10006001000400b004300b002d),
  (23615, 0x10006001000400b004300b002d),
  (23625, 0x10006001000400b004300b002d),
  (23635, 0x10006001000400b004300b002d),
  (23645, 0x10006001000400b004300c002c),
  (23655, 0x10006001000400b004300b002c),
  (23665, 0x10006001000400c004200b002c),
  (23675, 0x10006001000400b004200b002c),
  (23685, 0x10006001000400b004200b002c),
  (23695, 0x10006001000400b004200b002c),
  (23705, 0x10006001000400b004200b002c),
  (23715, 0x10006001000400b004200b002c),
  (23725, 0x10006001000400b004200b002c),
  (23735, 0x10006001000400b004100b002c),
  (23745, 0x10006001000400b004100b002b),
  (23755, 0x10006001000400b004100b002b),
  (23765, 0x10006001000400b004100b002b),
  (23775, 0x10006001000400b004100b002b),
  (23785, 0x10006001000400b004100b002b),
  (23795, 0x10006001000400a004100b002b),
  (23805, 0x10006001000400a004100b002b),
  (23815, 0x10006001000400b004000b002b),
  (23825, 0x10006001000400b004000a002b),
  (23835, 0x10006001000400b004000a002b),
  (23845, 0x10006001000400b004000a002b),
  (23855, 0x10006001000400a004000b002a),
  (23865, 0x10006001000400a004000b002a),
  (23875, 0x10006001000400a004000b002a),
  (23885, 0x10006001000400b003f00b002a),
  (23895, 0x10006001000400b003f00b002a),
  (23905, 0x10006001000400b003f00b002a),
  (23915, 0x10006001000400b003f00a002a),
  (23925, 0x10006001000400a003f00a002a),
  (23935, 0x10006001000400a003f00a002a),
  (23945, 0x10006001000400a003f00a002a),
  (23955, 0x10006001000400a003f00a002a),
  (23965, 0x10006001000400b003e00a002a),
  (23975, 0x10006001000400b003e00b0029),
  (23985, 0x10006001000400a003e00b0029),
  (23995, 0x10006001000400a003e00b0029),
  (24005, 0x10006001000400a003e00b0029),
  (24015, 0x10006001000400a003e00a0029),
  (24025, 0x10006001000400a003e00a0029),
  (24035, 0x10006001000400b003d00a0029),
  (24045, 0x10006001000400b003d00a0029),
  (24055, 0x10006001000400a003d00a0029),
  (24065, 0x10006001000400a003d00a0029),
  (24075, 0x10006001000400a003d00a0029),
  (24085, 0x10006001000400a003d00b0028),
  (24095, 0x10006001000400a003d00b0028),
  (24105, 0x10006001000400a003d00a0028),
  (24115, 0x10006001000400b003c00a0028),
  (24125, 0x10006001000400a003c00a0028),
  (24135, 0x10006001000400a003c00a0028),
  (24145, 0x10006001000400a003c00a0028),
  (24155, 0x10006001000400a003c00a0028),
  (24165, 0x10006001000400a003c00a0028),
  (24175, 0x10006001000400a003c00a0028)] = true := by
  decide +kernel

private theorem c6_192 : run g6 6 cl6 24185 [(24185, 0x10006001000400a003c00a0028),
  (24195, 0x10006001000400a003b00a0028),
  (24205, 0x10006001000400a003b00a0027),
  (24215, 0x10006001000400a003b00a0027),
  (24225, 0x10005001000300a003b00a0027),
  (24235, 0x10005001000300a003b00a0027),
  (24245, 0x10005001000300a003b00a0027),
  (24255, 0x10005001000300a003b00a0027),
  (24265, 0x100050010003009003b00a0027),
  (24275, 0x10005001000300a003a00a0027),
  (24285, 0x10005001000300a003a00a0027),
  (24295, 0x10005001000300a003a00a0027),
  (24305, 0x10005001000300a003a0090027),
  (24315, 0x10005001000300a003a0090027),
  (24325, 0x10005001000300a003a00a0026),
  (24335, 0x100050010003009003a00a0026),
  (24345, 0x100050010003009003a00a0026),
  (24355, 0x100050010003009003a00a0026),
  (24365, 0x10005001000300a003900a0026),
  (24375, 0x10005001000300a003900a0026),
  (24385, 0x10005001000300a003900a0026),
  (24395, 0x10005001000300a003900a0026),
  (24405, 0x10005001000300900390090026),
  (24415, 0x10005001000300900390090026),
  (24425, 0x10005001000300900390090026),
  (24435, 0x10005001000300900390090026),
  (24445, 0x10005001000300a00380090026),
  (24455, 0x10005001000300a003800a0025),
  (24465, 0x10005001000300a003800a0025),
  (24475, 0x10005001000300a003800a0025),
  (24485, 0x100050010003009003800a0025),
  (24495, 0x100050010003009003800a0025),
  (24505, 0x10005001000300900380090025),
  (24515, 0x10005001000300900380090025),
  (24525, 0x10005001000300900380090025),
  (24535, 0x10005001000300a00370090025),
  (24545, 0x10005001000300a00370090025),
  (24555, 0x10005001000300900370090025),
  (24565, 0x10005001000300900370090025),
  (24575, 0x10005001000300900370090025),
  (24585, 0x100050010003009003700a0024),
  (24595, 0x100050010003009003700a0024),
  (24605, 0x100050010003009003700a0024),
  (24615, 0x10005001000300900370090024),
  (24625, 0x10005001000300a00360090024),
  (24635, 0x10005001000300900360090024),
  (24645, 0x10005001000300900360090024),
  (24655, 0x10005001000300900360090024),
  (24665, 0x10005001000300900360090024),
  (24675, 0x10005001000300900360090024),
  (24685, 0x10005001000300900360090024),
  (24695, 0x10005001000300900360090024),
  (24705, 0x10005001000300900360090024),
  (24715, 0x10005001000300900350080024),
  (24725, 0x10005001000300900350090023),
  (24735, 0x10005001000300900350090023),
  (24745, 0x10005001000300900350090023),
  (24755, 0x10005001000300900350090023),
  (24765, 0x10005001000300900350090023),
  (24775, 0x10005001000300900350090023)] = true := by
  decide +kernel

private theorem c6_193 : run g6 6 cl6 24785 [(24785, 0x10005001000300900350090023),
  (24795, 0x10005001000300800350090023),
  (24805, 0x10005001000300900340090023),
  (24815, 0x10005001000300900340090023),
  (24825, 0x10005001000300900340090023),
  (24835, 0x10005001000300900340080023),
  (24845, 0x10005001000300900340080023),
  (24855, 0x10005001000300900340080023),
  (24865, 0x10005001000300900340090022),
  (24875, 0x10005001000300800340090022),
  (24885, 0x10005001000300800340090022),
  (24895, 0x10005001000300800340090022),
  (24905, 0x10005001000300900330090022),
  (24915, 0x10005001000300900330090022),
  (24925, 0x10005001000300900330090022),
  (24935, 0x10005001000300900330090022),
  (24945, 0x10005001000300900330080022),
  (24955, 0x10005001000300800330080022),
  (24965, 0x10005001000300800330080022),
  (24975, 0x5001000300800330080022),
  (24985, 0x5001000300800330080022),
  (24995, 0x5001000300800330080022),
  (25005, 0x5001000300900320090021),
  (25015, 0x5001000300900320090021),
  (25025, 0x5001000300900320090021),
  (25035, 0x5001000300800320090021),
  (25045, 0x5001000300800320090021),
  (25055, 0x5001000300800320090021),
  (25065, 0x5001000300800320080021),
  (25075, 0x5001000300800320080021),
  (25085, 0x5001000300800320080021),
  (25095, 0x5001000300800320080021),
  (25105, 0x5001000300900310080021),
  (25115, 0x5001000300900310080021),
  (25125, 0x10004001000300800310080021),
  (25135, 0x10004001000300800310080021),
  (25145, 0x10004001000300800310080021),
  (25155, 0x10004001000300800310090020),
  (25165, 0x10004001000300800310090020),
  (25175, 0x10004001000300800310090020),
  (25185, 0x10004001000300800310080020),
  (25195, 0x10004001000300800310080020),
  (25205, 0x10004001000300900300080020),
  (25215, 0x10004001000300800300080020),
  (25225, 0x10004001000300800300080020),
  (25235, 0x10004001000300800300080020),
  (25245, 0x10004001000300800300080020),
  (25255, 0x10004001000300800300080020),
  (25265, 0x10004001000300800300080020),
  (25275, 0x10004001000300800300080020),
  (25285, 0x10004001000300800300080020),
  (25295, 0x10004001000300800300080020),
  (25305, 0x100040010003008002f0080020),
  (25315, 0x100040010003008002f008001f),
  (25325, 0x100040000003008002f008001f),
  (25335, 0x100040000003008002f008001f),
  (25345, 0x100040000003008002f008001f),
  (25355, 0x100040000003008002f008001f),
  (25365, 0x100040000003008002f008001f),
  (25375, 0x100040000003008002f008001f),
  (25385, 0x100040000003008002f008001f)] = true := by
  decide +kernel

private theorem c6_194 : run g6 6 cl6 25395 [(25395, 0x100040000003007002f008001f),
  (25405, 0x100040000003007002f008001f),
  (25415, 0x100040000003008002e008001f),
  (25425, 0x100040000003008002e008001f),
  (25435, 0x100040000003008002e008001f),
  (25445, 0x100040000003008002e007001f),
  (25455, 0x100040000003008002e007001f),
  (25465, 0x100040000003008002e007001f),
  (25475, 0x100040000003008002e008001e),
  (25485, 0x100040000003008002e008001e),
  (25495, 0x100040000003007002e008001e),
  (25505, 0x100040000003007002e008001e),
  (25515, 0x100040000003007002e008001e),
  (25525, 0x100040000003008002d008001e),
  (25535, 0x100040000003008002d008001e),
  (25545, 0x100040000003008002d008001e),
  (25555, 0x100040000003008002d008001e),
  (25565, 0x100040000003008002d008001e),
  (25575, 0x100040000003008002d007001e),
  (25585, 0x100040000003007002d007001e),
  (25595, 0x100040000003007002d007001e),
  (25605, 0x100040000003007002d007001e),
  (25615, 0x100040000003007002d007001e),
  (25625, 0x100040000003007002d007001e),
  (25635, 0x100040000003008002c007001e),
  (25645, 0x100040000003008002c008001d),
  (25655, 0x100040010002008002c008001d),
  (25665, 0x100040010002008002c008001d),
  (25675, 0x100040010002008002c008001d),
  (25685, 0x100040010002007002c008001d),
  (25695, 0x100040010002007002c008001d),
  (25705, 0x100040010002007002c008001d),
  (25715, 0x100040010002007002c007001d),
  (25725, 0x100040010002007002c007001d),
  (25735, 0x100040010002007002c007001d),
  (25745, 0x100040010002007002c007001d),
  (25755, 0x100040010002008002b007001d),
  (25765, 0x100040010002008002b007001d),
  (25775, 0x100040010002008002b007001d),
  (25785, 0x100040010002007002b007001d),
  (25795, 0x100040010002007002b007001d),
  (25805, 0x100040010002007002b007001d),
  (25815, 0x100040010002007002b007001d),
  (25825, 0x100040010002007002b008001c),
  (25835, 0x100040010002007002b008001c),
  (25845, 0x100040010002007002b008001c),
  (25855, 0x100040010002007002b007001c),
  (25865, 0x100040010002007002b007001c),
  (25875, 0x100040010002008002a007001c),
  (25885, 0x100040010002007002a007001c),
  (25895, 0x100040010002007002a007001c),
  (25905, 0x40010002007002a007001c),
  (25915, 0x40010002007002a007001c),
  (25925, 0x40010002007002a007001c),
  (25935, 0x40010002007002a007001c),
  (25945, 0x40010002007002a007001c),
  (25955, 0x40010002007002a007001c),
  (25965, 0x40010002007002a007001c),
  (25975, 0x40010002007002a007001c),
  (25985, 0x40010002007002a007001c),
  (25995, 0x400100020070029006001c),
  (26005, 0x400100020070029007001b)] = true := by
  decide +kernel

private theorem c6_195 : run g6 6 cl6 26015 [(26015, 0x400100020070029007001b),
  (26025, 0x400100020070029007001b),
  (26035, 0x400100020070029007001b),
  (26045, 0x400100020070029007001b),
  (26055, 0x400100020070029007001b),
  (26065, 0x400100020070029007001b),
  (26075, 0x400100020070029007001b),
  (26085, 0x400100020070029007001b),
  (26095, 0x400100020070029007001b),
  (26105, 0x400100020060029007001b),
  (26115, 0x400100020060029007001b),
  (26125, 0x400100020070028007001b),
  (26135, 0x400100020070028007001b),
  (26145, 0x400100020070028007001b),
  (26155, 0x400100020070028006001b),
  (26165, 0x400100020070028006001b),
  (26175, 0x400100020070028006001b),
  (26185, 0x400100020070028006001b),
  (26195, 0x400100020070028007001a),
  (26205, 0x400100020070028007001a),
  (26215, 0x400100020060028007001a),
  (26225, 0x400100020060028007001a),
  (26235, 0x400100020060028007001a),
  (26245, 0x400100020060028007001a),
  (26255, 0x400100020070027007001a),
  (26265, 0x1000300100020070027007001a),
  (26275, 0x1000300100020070027007001a),
  (26285, 0x1000300100020070027007001a),
  (26295, 0x1000300100020070027007001a),
  (26305, 0x1000300100020070027006001a),
  (26315, 0x1000300100020070027006001a),
  (26325, 0x1000300100020060027006001a),
  (26335, 0x1000300100020060027006001a),
  (26345, 0x1000300100020060027006001a),
  (26355, 0x1000300100020060027006001a),
  (26365, 0x1000300100020060027006001a),
  (26375, 0x1000300100020060027006001a),
  (26385, 0x1000300100020070026006001a),
  (26395, 0x10003001000200700260070019),
  (26405, 0x10003001000200700260070019),
  (26415, 0x10003001000200700260070019),
  (26425, 0x10003001000200700260070019),
  (26435, 0x10003001000200700260070019),
  (26445, 0x10003001000200600260070019),
  (26455, 0x10003001000200600260070019),
  (26465, 0x10003001000200600260070019),
  (26475, 0x10003001000200600260060019),
  (26485, 0x10003001000200600260060019),
  (26495, 0x10003001000200600260060019),
  (26505, 0x10003001000200600260060019),
  (26515, 0x10003001000200600260060019),
  (26525, 0x10003001000200700250060019),
  (26535, 0x10003001000200700250060019),
  (26545, 0x10003001000200700250060019),
  (26555, 0x10003001000200700250060019),
  (26565, 0x10003001000200600250060019),
  (26575, 0x10003001000200600250060019),
  (26585, 0x10003001000200600250060019),
  (26595, 0x10003001000200600250060019),
  (26605, 0x10003001000200600250070018),
  (26615, 0x10003001000200600250070018)] = true := by
  decide +kernel

private theorem c6_196 : run g6 6 cl6 26625 [(26625, 0x10003001000200600250070018),
  (26635, 0x10003001000200600250070018),
  (26645, 0x10003001000200600250060018),
  (26655, 0x10003001000200600250060018),
  (26665, 0x10003001000200700240060018),
  (26675, 0x10003001000200700240060018),
  (26685, 0x10003001000200600240060018),
  (26695, 0x10003001000200600240060018),
  (26705, 0x10003001000200600240060018),
  (26715, 0x10003001000200600240060018),
  (26725, 0x10003001000200600240060018),
  (26735, 0x10003001000200600240060018),
  (26745, 0x10003001000200600240060018),
  (26755, 0x10003001000200600240060018),
  (26765, 0x10003001000200600240060018),
  (26775, 0x10003001000200600240060018),
  (26785, 0x10003001000200600240060018),
  (26795, 0x10003001000200600240060018),
  (26805, 0x10003001000200600240060018),
  (26815, 0x10003001000200600230060017),
  (26825, 0x10003000000200600230060017),
  (26835, 0x10003000000200600230060017),
  (26845, 0x10003000000200600230060017),
  (26855, 0x10003000000200600230060017),
  (26865, 0x10003000000200600230060017),
  (26875, 0x10003000000200600230060017),
  (26885, 0x10003000000200600230060017),
  (26895, 0x10003000000200600230060017),
  (26905, 0x10003000000200600230060017),
  (26915, 0x10003000000200600230060017),
  (26925, 0x10003000000200600230060017),
  (26935, 0x10003000000200600230060017),
  (26945, 0x10003000000200500230060017),
  (26955, 0x10003000000200500230060017),
  (26965, 0x10003000000200600220060017),
  (26975, 0x10003000000200600220060017),
  (26985, 0x10003000000200600220060017),
  (26995, 0x10003000000200600220050017),
  (27005, 0x10003000000200600220050017),
  (27015, 0x10003000000200600220050017),
  (27025, 0x10003000000200600220050017),
  (27035, 0x10003000000200600220050017),
  (27045, 0x10003000000200600220060016),
  (27055, 0x10003000000200600220060016),
  (27065, 0x10003000000200600220060016),
  (27075, 0x10003000000200500220060016),
  (27085, 0x10003000000200500220060016),
  (27095, 0x3000000200500220060016),
  (27105, 0x3000000200500220060016),
  (27115, 0x3000000200500220060016),
  (27125, 0x3000000200600210060016),
  (27135, 0x3000000200600210060016),
  (27145, 0x3000000200600210060016),
  (27155, 0x3000000200600210060016),
  (27165, 0x3000000200600210060016),
  (27175, 0x3000000200600210060016),
  (27185, 0x3000000200600210050016),
  (27195, 0x3000000200600210050016),
  (27205, 0x3000000200600210050016),
  (27215, 0x3000000200500210050016),
  (27225, 0x3000000200500210050016),
  (27235, 0x3000000200500210050016)] = true := by
  decide +kernel

private theorem c6_197 : run g6 6 cl6 27245 [(27245, 0x3000000200500210050016),
  (27255, 0x3000000200500210050016),
  (27265, 0x3000000200500210050016),
  (27275, 0x3000000200500210050016),
  (27285, 0x3000000200600200050016),
  (27295, 0x3000000200600200060015),
  (27305, 0x3000000200600200060015),
  (27315, 0x3000000200600200060015),
  (27325, 0x3000000200600200060015),
  (27335, 0x3000000200600200060015),
  (27345, 0x3000000200600200060015),
  (27355, 0x3000000200500200060015),
  (27365, 0x3000000200500200060015),
  (27375, 0x3000000200500200060015),
  (27385, 0x3000000200500200050015),
  (27395, 0x3000000200500200050015),
  (27405, 0x3000000200500200050015),
  (27415, 0x3000000200500200050015),
  (27425, 0x3000000200500200050015),
  (27435, 0x3000000200500200050015),
  (27445, 0x3000000200500200050015),
  (27455, 0x30000002006001f0050015),
  (27465, 0x30000002006001f0050015),
  (27475, 0x30000002006001f0050015),
  (27485, 0x30000002006001f0050015),
  (27495, 0x30000002006001f0050015),
  (27505, 0x30000002005001f0050015),
  (27515, 0x30000002005001f0050015),
  (27525, 0x30000002005001f0050015),
  (27535, 0x30000002005001f0050015),
  (27545, 0x30000002005001f0060014),
  (27555, 0x30000002005001f0060014),
  (27565, 0x30000002005001f0060014),
  (27575, 0x30000002005001f0060014),
  (27585, 0x30000002005001f0060014),
  (27595, 0x30000002005001f0050014),
  (27605, 0x30000002005001f0050014),
  (27615, 0x30000002005001f0050014),
  (27625, 0x30000002006001e0050014),
  (27635, 0x30000002006001e0050014),
  (27645, 0x30000002006001e0050014),
  (27655, 0x30000002005001e0050014),
  (27665, 0x30000002005001e0050014),
  (27675, 0x30000002005001e0050014),
  (27685, 0x30000002005001e0050014),
  (27695, 0x30000002005001e0050014),
  (27705, 0x30000002005001e0050014),
  (27715, 0x30000002005001e0050014),
  (27725, 0x30000002005001e0050014),
  (27735, 0x30000002005001e0050014),
  (27745, 0x30000002005001e0050014),
  (27755, 0x30000002005001e0050014),
  (27765, 0x30000002005001e0050014),
  (27775, 0x30000002005001e0050014),
  (27785, 0x30000002005001e0050014),
  (27795, 0x30000002005001e0050014),
  (27805, 0x30000002004001e0050014),
  (27815, 0x30000002005001d0050013),
  (27825, 0x100020010001005001d0050013),
  (27835, 0x100020010001005001d0050013),
  (27845, 0x100020010001005001d0050013),
  (27855, 0x100020010001005001d0050013),
  (27865, 0x100020010001005001d0050013)] = true := by
  decide +kernel

private theorem c6_198 : run g6 6 cl6 27875 [(27875, 0x100020010001005001d0050013),
  (27885, 0x100020010001005001d0050013),
  (27895, 0x100020010001005001d0050013),
  (27905, 0x100020010001005001d0050013),
  (27915, 0x100020010001005001d0050013),
  (27925, 0x100020010001005001d0050013),
  (27935, 0x100020010001005001d0050013),
  (27945, 0x100020010001005001d0050013),
  (27955, 0x100020010001005001d0050013),
  (27965, 0x100020010001005001d0050013),
  (27975, 0x100020010001004001d0050013),
  (27985, 0x100020010001004001d0050013),
  (27995, 0x100020010001004001d0050013),
  (28005, 0x100020010001005001c0050013),
  (28015, 0x100020010001005001c0050013),
  (28025, 0x100020010001005001c0050013),
  (28035, 0x100020010001005001c0050013),
  (28045, 0x100020010001005001c0040013),
  (28055, 0x100020010001005001c0040013),
  (28065, 0x100020010001005001c0040013),
  (28075, 0x100020010001005001c0040013),
  (28085, 0x100020010001005001c0040013),
  (28095, 0x100020010001005001c0040013),
  (28105, 0x100020010001005001c0050012),
  (28115, 0x100020010001005001c0050012),
  (28125, 0x100020010001005001c0050012),
  (28135, 0x100020010001005001c0050012),
  (28145, 0x100020010001004001c0050012),
  (28155, 0x100020010001004001c0050012),
  (28165, 0x100020010001004001c0050012),
  (28175, 0x100020010001004001c0050012),
  (28185, 0x100020010001004001c0050012),
  (28195, 0x100020010001005001b0050012),
  (28205, 0x100020010001005001b0050012),
  (28215, 0x100020010001005001b0050012),
  (28225, 0x100020010001005001b0050012),
  (28235, 0x100020010001005001b0050012),
  (28245, 0x100020010001005001b0050012),
  (28255, 0x100020010001005001b0050012),
  (28265, 0x100020010001005001b0050012),
  (28275, 0x100020010001005001b0050012),
  (28285, 0x100020010001005001b0040012),
  (28295, 0x100020010001005001b0040012),
  (28305, 0x100020010001005001b0040012),
  (28315, 0x100020010001004001b0040012),
  (28325, 0x100020010001004001b0040012),
  (28335, 0x100020010001004001b0040012),
  (28345, 0x100020010001004001b0040012),
  (28355, 0x100020010001004001b0040012),
  (28365, 0x100020010001004001b0040012),
  (28375, 0x100020010001004001b0040012),
  (28385, 0x100020010001004001b0040012),
  (28395, 0x100020010001004001b0040012),
  (28405, 0x100020010001005001a0040012),
  (28415, 0x100020010001005001a0050011),
  (28425, 0x100020010001005001a0050011),
  (28435, 0x100020010001005001a0050011),
  (28445, 0x100020010001005001a0050011),
  (28455, 0x100020010001005001a0050011),
  (28465, 0x100020010001005001a0050011),
  (28475, 0x100020010001005001a0050011),
  (28485, 0x100020010001005001a0050011),
  (28495, 0x100020010001004001a0050011)] = true := by
  decide +kernel

private theorem c6_199 : run g6 6 cl6 28505 [(28505, 0x100020010001004001a0050011),
  (28515, 0x100020010001004001a0050011),
  (28525, 0x100020010001004001a0050011),
  (28535, 0x100020010001004001a0040011),
  (28545, 0x100020010001004001a0040011),
  (28555, 0x100020010001004001a0040011),
  (28565, 0x100020010001004001a0040011),
  (28575, 0x100020010001004001a0040011),
  (28585, 0x100020010001004001a0040011),
  (28595, 0x100020010001004001a0040011),
  (28605, 0x100020010001004001a0040011),
  (28615, 0x100020010001004001a0040011),
  (28625, 0x10002001000100500190040011),
  (28635, 0x10002001000100500190040011),
  (28645, 0x10002001000100500190040011),
  (28655, 0x10002001000100500190040011),
  (28665, 0x10002001000100500190040011),
  (28675, 0x10002001000100500190040011),
  (28685, 0x10002001000100400190040011),
  (28695, 0x2001000100400190040011),
  (28705, 0x2001000100400190040011),
  (28715, 0x2001000100400190040011),
  (28725, 0x2001000100400190040011),
  (28735, 0x2001000100400190050010),
  (28745, 0x2001000100400190050010),
  (28755, 0x2001000100400190050010),
  (28765, 0x2001000100400190050010),
  (28775, 0x2001000100400190050010),
  (28785, 0x2001000100400190050010),
  (28795, 0x2001000100400190050010),
  (28805, 0x2001000100400190040010),
  (28815, 0x2001000100400190040010),
  (28825, 0x2001000100400190040010),
  (28835, 0x2001000100400190040010),
  (28845, 0x2001000100500180040010),
  (28855, 0x2001000100500180040010),
  (28865, 0x2001000100500180040010),
  (28875, 0x2001000100400180040010),
  (28885, 0x2001000100400180040010),
  (28895, 0x2001000100400180040010),
  (28905, 0x2001000100400180040010),
  (28915, 0x2001000100400180040010),
  (28925, 0x2001000100400180040010),
  (28935, 0x2001000100400180040010),
  (28945, 0x2001000100400180040010),
  (28955, 0x2001000100400180040010),
  (28965, 0x2001000100400180040010),
  (28975, 0x2001000100400180040010),
  (28985, 0x2001000100400180040010),
  (28995, 0x2001000100400180040010),
  (29005, 0x2001000100400180040010),
  (29015, 0x2001000100400180040010),
  (29025, 0x2001000100400180040010),
  (29035, 0x2001000100400180040010),
  (29045, 0x2001000100400180040010),
  (29055, 0x2001000100400180040010),
  (29065, 0x2001000100400180040010),
  (29075, 0x2001000100400180040010),
  (29085, 0x200100010040017004000f),
  (29095, 0x200000010040017004000f),
  (29105, 0x200000010040017004000f),
  (29115, 0x200000010040017004000f),
  (29125, 0x200000010040017004000f)] = true := by
  decide +kernel

private theorem c6_200 : run g6 6 cl6 29135 [(29135, 0x200000010040017004000f),
  (29145, 0x200000010040017004000f),
  (29155, 0x200000010040017004000f),
  (29165, 0x200000010040017004000f),
  (29175, 0x200000010040017004000f),
  (29185, 0x200000010040017004000f),
  (29195, 0x200000010040017004000f),
  (29205, 0x200000010040017004000f),
  (29215, 0x200000010040017004000f),
  (29225, 0x200000010040017004000f),
  (29235, 0x200000010040017004000f),
  (29245, 0x200000010040017004000f),
  (29255, 0x200000010040017004000f),
  (29265, 0x200000010040017004000f),
  (29275, 0x200000010040017004000f),
  (29285, 0x200000010040017004000f),
  (29295, 0x200000010030017004000f),
  (29305, 0x200000010030017004000f),
  (29315, 0x200000010030017004000f),
  (29325, 0x200000010030017004000f),
  (29335, 0x200000010040016004000f),
  (29345, 0x200000010040016004000f),
  (29355, 0x200000010040016004000f),
  (29365, 0x200000010040016004000f),
  (29375, 0x200000010040016004000f),
  (29385, 0x200000010040016003000f),
  (29395, 0x200000010040016003000f),
  (29405, 0x200000010040016003000f),
  (29415, 0x200000010040016003000f),
  (29425, 0x200000010040016003000f),
  (29435, 0x200000010040016003000f),
  (29445, 0x200000010040016003000f),
  (29455, 0x200000010040016003000f),
  (29465, 0x200000010040016004000e),
  (29475, 0x200000010040016004000e),
  (29485, 0x200000010040016004000e),
  (29495, 0x200000010040016004000e),
  (29505, 0x200000010040016004000e),
  (29515, 0x200000010030016004000e),
  (29525, 0x200000010030016004000e),
  (29535, 0x200000010030016004000e),
  (29545, 0x200000010030016004000e),
  (29555, 0x200000010030016004000e),
  (29565, 0x200000010030016004000e),
  (29575, 0x200000010030016004000e),
  (29585, 0x200000010030016004000e),
  (29595, 0x200000010040015004000e),
  (29605, 0x200000010040015004000e),
  (29615, 0x200000010040015004000e),
  (29625, 0x200000010040015004000e),
  (29635, 0x200000010040015004000e),
  (29645, 0x200000010040015004000e),
  (29655, 0x200000010040015004000e),
  (29665, 0x200000010040015004000e),
  (29675, 0x200000010040015004000e),
  (29685, 0x200000010040015004000e),
  (29695, 0x200000010040015004000e),
  (29705, 0x200000010040015003000e),
  (29715, 0x200000010040015003000e),
  (29725, 0x200000010040015003000e),
  (29735, 0x200000010040015003000e),
  (29745, 0x200000010040015003000e),
  (29755, 0x200000010030015003000e),
  (29765, 0x200000010030015003000e)] = true := by
  decide +kernel

private theorem c6_201 : run g6 6 cl6 29775 [(29775, 0x200000010030015003000e),
  (29785, 0x200000010030015003000e),
  (29795, 0x200000010030015003000e),
  (29805, 0x200000010030015003000e),
  (29815, 0x200000010030015003000e),
  (29825, 0x200000010030015003000e),
  (29835, 0x200000010030015003000e),
  (29845, 0x200000010030015003000e),
  (29855, 0x200000010030015003000e),
  (29865, 0x200000010030015003000e),
  (29875, 0x200000010040014004000d),
  (29885, 0x200000010040014004000d),
  (29895, 0x200000010040014004000d),
  (29905, 0x200000010040014004000d),
  (29915, 0x200000010040014004000d),
  (29925, 0x200000010040014004000d),
  (29935, 0x200000010040014004000d),
  (29945, 0x200000010040014004000d),
  (29955, 0x200000010040014004000d),
  (29965, 0x200000010040014004000d),
  (29975, 0x200000010040014004000d),
  (29985, 0x200000010040014004000d),
  (29995, 0x200000010030014004000d),
  (30005, 0x200000010030014004000d),
  (30015, 0x200000010030014004000d),
  (30025, 0x200000010030014004000d),
  (30035, 0x200000010030014004000d),
  (30045, 0x200000010030014003000d),
  (30055, 0x200000010030014003000d),
  (30065, 0x200000010030014003000d),
  (30075, 0x200000010030014003000d),
  (30085, 0x200000010030014003000d),
  (30095, 0x200000010030014003000d),
  (30105, 0x200000010030014003000d),
  (30115, 0x200000010030014003000d),
  (30125, 0x200000010030014003000d),
  (30135, 0x200000010030014003000d),
  (30145, 0x200000010030014003000d),
  (30155, 0x200000010030014003000d),
  (30165, 0x200000010040013003000d),
  (30175, 0x1000100000010040013003000d),
  (30185, 0x1000100000010040013003000d),
  (30195, 0x1000100000010040013003000d),
  (30205, 0x1000100000010040013003000d),
  (30215, 0x1000100000010040013003000d),
  (30225, 0x1000100000010040013003000d),
  (30235, 0x1000100000010040013003000d),
  (30245, 0x1000100000010040013003000d),
  (30255, 0x1000100000010030013003000d),
  (30265, 0x1000100000010030013003000d),
  (30275, 0x1000100000010030013003000d),
  (30285, 0x1000100000010030013003000d),
  (30295, 0x1000100000010030013003000d),
  (30305, 0x1000100000010030013003000d),
  (30315, 0x1000100000010030013003000d),
  (30325, 0x1000100000010030013004000c),
  (30335, 0x1000100000010030013004000c),
  (30345, 0x1000100000010030013004000c),
  (30355, 0x1000100000010030013004000c),
  (30365, 0x1000100000010030013004000c),
  (30375, 0x1000100000010030013004000c),
  (30385, 0x1000100000010030013004000c),
  (30395, 0x1000100000010030013004000c),
  (30405, 0x1000100000010030013004000c)] = true := by
  decide +kernel

private theorem c6_202 : run g6 6 cl6 30415 [(30415, 0x1000100000010030013003000c),
  (30425, 0x1000100000010030013003000c),
  (30435, 0x1000100000010030013003000c),
  (30445, 0x1000100000010030013003000c),
  (30455, 0x1000100000010030013003000c),
  (30465, 0x1000100000010030013003000c),
  (30475, 0x1000100000010040012003000c),
  (30485, 0x1000100000010040012003000c),
  (30495, 0x1000100000010040012003000c),
  (30505, 0x1000100000010040012003000c),
  (30515, 0x1000100000010040012003000c),
  (30525, 0x1000100000010030012003000c),
  (30535, 0x1000100000010030012003000c),
  (30545, 0x1000100000010030012003000c),
  (30555, 0x1000100000010030012003000c),
  (30565, 0x1000100000010030012003000c),
  (30575, 0x1000100000010030012003000c),
  (30585, 0x1000100000010030012003000c),
  (30595, 0x1000100000010030012003000c),
  (30605, 0x1000100000010030012003000c),
  (30615, 0x1000100000010030012003000c),
  (30625, 0x1000100000010030012003000c),
  (30635, 0x1000100000010030012003000c),
  (30645, 0x1000100000010030012003000c),
  (30655, 0x1000100000010030012003000c),
  (30665, 0x1000100000010030012003000c),
  (30675, 0x1000100000010030012003000c),
  (30685, 0x1000100000010030012003000c),
  (30695, 0x1000100000010030012003000c),
  (30705, 0x1000100000010030012003000c),
  (30715, 0x1000100000010030012003000c),
  (30725, 0x1000100000010030012003000c),
  (30735, 0x1000100000010030012003000c),
  (30745, 0x1000100000010030012003000c),
  (30755, 0x1000100000010030012003000c),
  (30765, 0x1000100000010030012003000c),
  (30775, 0x1000100000010030012003000c),
  (30785, 0x1000100000010030012003000c),
  (30795, 0x1000100000010030012003000c),
  (30805, 0x1000100000010020012003000c),
  (30815, 0x1000100000010030011003000b),
  (30825, 0x1000100000010030011003000b),
  (30835, 0x1000100000010030011003000b),
  (30845, 0x1000100000010030011003000b),
  (30855, 0x1000100000010030011003000b),
  (30865, 0x1000100000010030011003000b),
  (30875, 0x1000100000010030011003000b),
  (30885, 0x1000100000010030011003000b),
  (30895, 0x1000100000010030011003000b),
  (30905, 0x1000100000010030011003000b),
  (30915, 0x1000100000010030011003000b),
  (30925, 0x1000100000010030011003000b),
  (30935, 0x1000100000010030011003000b),
  (30945, 0x1000100000010030011003000b),
  (30955, 0x1000100000010030011003000b),
  (30965, 0x1000100000010030011003000b),
  (30975, 0x1000100000010030011003000b),
  (30985, 0x1000100000010030011003000b),
  (30995, 0x1000100000010030011003000b),
  (31005, 0x1000100000010030011003000b),
  (31015, 0x1000100000010030011003000b),
  (31025, 0x1000100000010030011003000b),
  (31035, 0x1000100000010030011003000b),
  (31045, 0x1000100000010030011003000b)] = true := by
  decide +kernel

private theorem c6_203 : run g6 6 cl6 31055 [(31055, 0x1000100000010030011003000b),
  (31065, 0x1000100000010030011003000b),
  (31075, 0x1000100000010030011003000b),
  (31085, 0x1000100000010030011003000b),
  (31095, 0x1000100000010030011003000b),
  (31105, 0x1000100000010030011003000b),
  (31115, 0x100000010020011003000b),
  (31125, 0x100000010020011003000b),
  (31135, 0x100000010020011003000b),
  (31145, 0x100000010020011003000b),
  (31155, 0x100000010020011003000b),
  (31165, 0x100000010030010003000b),
  (31175, 0x100000010030010003000b),
  (31185, 0x100000010030010003000b),
  (31195, 0x100000010030010003000b),
  (31205, 0x100000010030010003000b),
  (31215, 0x100000010030010003000b),
  (31225, 0x100000010030010003000b),
  (31235, 0x100000010030010003000b),
  (31245, 0x100000010030010002000b),
  (31255, 0x100000010030010002000b),
  (31265, 0x100000010030010002000b),
  (31275, 0x100000010030010002000b),
  (31285, 0x100000010030010002000b),
  (31295, 0x100000010030010002000b),
  (31305, 0x100000010030010002000b),
  (31315, 0x100000010030010002000b),
  (31325, 0x100000010030010002000b),
  (31335, 0x100000010030010002000b),
  (31345, 0x100000010030010002000b),
  (31355, 0x100000010030010003000a),
  (31365, 0x100000010030010003000a),
  (31375, 0x100000010030010003000a),
  (31385, 0x100000010030010003000a),
  (31395, 0x100000010030010003000a),
  (31405, 0x100000010030010003000a),
  (31415, 0x100000010030010003000a),
  (31425, 0x100000010030010003000a),
  (31435, 0x100000010020010003000a),
  (31445, 0x100000010020010003000a),
  (31455, 0x100000010020010003000a),
  (31465, 0x100000010020010003000a),
  (31475, 0x100000010020010003000a),
  (31485, 0x100000010020010003000a),
  (31495, 0x100000010020010003000a),
  (31505, 0x100000010020010003000a),
  (31515, 0x100000010020010003000a),
  (31525, 0x100000010020010003000a),
  (31535, 0x100000010020010003000a),
  (31545, 0x10000001003000f003000a),
  (31555, 0x10000001003000f003000a),
  (31565, 0x10000001003000f003000a),
  (31575, 0x10000001003000f003000a),
  (31585, 0x10000001003000f003000a),
  (31595, 0x10000001003000f003000a),
  (31605, 0x10000001003000f003000a),
  (31615, 0x10000001003000f003000a),
  (31625, 0x10000001003000f003000a),
  (31635, 0x10000001003000f003000a),
  (31645, 0x10000001003000f003000a),
  (31655, 0x10000001003000f003000a),
  (31665, 0x10000001003000f003000a),
  (31675, 0x10000001003000f003000a),
  (31685, 0x10000001003000f003000a)] = true := by
  decide +kernel

private theorem c6_204 : run g6 6 cl6 31695 [(31695, 0x10000001003000f003000a),
  (31705, 0x10000001003000f002000a),
  (31715, 0x10000001003000f002000a),
  (31725, 0x10000001003000f002000a),
  (31735, 0x10000001003000f002000a),
  (31745, 0x10000001003000f002000a),
  (31755, 0x10000001003000f002000a),
  (31765, 0x10000001003000f002000a),
  (31775, 0x10000001002000f002000a),
  (31785, 0x10000001002000f002000a),
  (31795, 0x10000001002000f002000a),
  (31805, 0x10000001002000f002000a),
  (31815, 0x10000001002000f002000a),
  (31825, 0x10000001002000f002000a),
  (31835, 0x10000001002000f002000a),
  (31845, 0x10000001002000f002000a),
  (31855, 0x10000001002000f002000a),
  (31865, 0x10000001002000f002000a),
  (31875, 0x10000001002000f002000a),
  (31885, 0x10000001002000f002000a),
  (31895, 0x10000001002000f002000a),
  (31905, 0x10000001002000f002000a),
  (31915, 0x10000001002000f002000a),
  (31925, 0x10000001002000f002000a),
  (31935, 0x10000001002000f002000a),
  (31945, 0x10000001002000f002000a),
  (31955, 0x10000001003000e0030009),
  (31965, 0x10010000003000e0030009),
  (31975, 0x10010000003000e0030009),
  (31985, 0x10010000003000e0030009),
  (31995, 0x10010000003000e0030009),
  (32005, 0x10010000003000e0030009),
  (32015, 0x10010000003000e0030009),
  (32025, 0x10010000003000e0030009),
  (32035, 0x10010000003000e0030009),
  (32045, 0x10010000003000e0030009),
  (32055, 0x10010000003000e0030009),
  (32065, 0x10010000003000e0030009),
  (32075, 0x10010000003000e0030009),
  (32085, 0x10010000003000e0030009),
  (32095, 0x10010000003000e0030009),
  (32105, 0x10010000003000e0030009),
  (32115, 0x10010000003000e0030009),
  (32125, 0x10010000003000e0030009),
  (32135, 0x10010000003000e0030009),
  (32145, 0x10010000002000e0030009),
  (32155, 0x10010000002000e0030009),
  (32165, 0x10010000002000e0030009),
  (32175, 0x10010000002000e0030009),
  (32185, 0x10010000002000e0030009),
  (32195, 0x10010000002000e0030009),
  (32205, 0x10010000002000e0030009),
  (32215, 0x10010000002000e0020009),
  (32225, 0x10010000002000e0020009),
  (32235, 0x10010000002000e0020009),
  (32245, 0x10010000002000e0020009),
  (32255, 0x10010000002000e0020009),
  (32265, 0x10010000002000e0020009),
  (32275, 0x10010000002000e0020009),
  (32285, 0x10010000002000e0020009),
  (32295, 0x10010000002000e0020009),
  (32305, 0x10010000002000e0020009),
  (32315, 0x10010000002000e0020009),
  (32325, 0x10010000002000e0020009)] = true := by
  decide +kernel

private theorem c6_205 : run g6 6 cl6 32335 [(32335, 0x10010000002000e0020009),
  (32345, 0x10010000002000e0020009),
  (32355, 0x10010000002000e0020009),
  (32365, 0x10010000002000e0020009),
  (32375, 0x10010000002000e0020009),
  (32385, 0x10010000002000e0020009),
  (32395, 0x10010000002000e0020009),
  (32405, 0x10010000003000d0020009),
  (32415, 0x10010000003000d0020009),
  (32425, 0x10010000003000d0020009),
  (32435, 0x10010000003000d0020009),
  (32445, 0x10010000003000d0020009),
  (32455, 0x10010000003000d0020009),
  (32465, 0x10010000003000d0020009),
  (32475, 0x10010000003000d0020009),
  (32485, 0x10010000003000d0020009),
  (32495, 0x10010000003000d0020009),
  (32505, 0x10010000003000d0020009),
  (32515, 0x10010000003000d0020009),
  (32525, 0x10010000003000d0020009),
  (32535, 0x10010000002000d0020009),
  (32545, 0x10010000002000d0020009),
  (32555, 0x10010000002000d0020009),
  (32565, 0x10010000002000d0020009),
  (32575, 0x10010000002000d0020009),
  (32585, 0x10010000002000d0020009),
  (32595, 0x10010000002000d0020009),
  (32605, 0x10010000002000d0020009),
  (32615, 0x10010000002000d0020009),
  (32625, 0x10010000002000d0020009),
  (32635, 0x10010000002000d0030008),
  (32645, 0x10010000002000d0030008),
  (32655, 0x10010000002000d0030008),
  (32665, 0x10010000002000d0030008),
  (32675, 0x10010000002000d0030008),
  (32685, 0x10010000002000d0030008),
  (32695, 0x10010000002000d0030008),
  (32705, 0x10010000002000d0030008),
  (32715, 0x10010000002000d0030008),
  (32725, 0x10010000002000d0030008),
  (32735, 0x10010000002000d0030008),
  (32745, 0x10010000002000d0030008),
  (32755, 0x10010000002000d0030008),
  (32765, 0x10010000002000d0030008),
  (32775, 0x10010000002000d0030008),
  (32785, 0x10010000002000d0020008),
  (32795, 0x10010000002000d0020008),
  (32805, 0x10010000002000d0020008),
  (32815, 0x10010000002000d0020008),
  (32825, 0x10010000002000d0020008),
  (32835, 0x10010000002000d0020008),
  (32845, 0x10010000002000d0020008),
  (32855, 0x10010000002000d0020008),
  (32865, 0x10010000002000d0020008),
  (32875, 0x10010000002000d0020008),
  (32885, 0x10010000003000c0020008),
  (32895, 0x10010000003000c0020008),
  (32905, 0x10010000003000c0020008),
  (32915, 0x10010000003000c0020008),
  (32925, 0x10010000003000c0020008),
  (32935, 0x10010000003000c0020008),
  (32945, 0x10010000003000c0020008),
  (32955, 0x10010000002000c0020008),
  (32965, 0x10010000002000c0020008)] = true := by
  decide +kernel

private theorem c6_206 : run g6 6 cl6 32975 [(32975, 0x10010000002000c0020008),
  (32985, 0x10010000002000c0020008),
  (32995, 0x10010000002000c0020008),
  (33005, 0x10010000002000c0020008),
  (33015, 0x10010000002000c0020008),
  (33025, 0x10010000002000c0020008),
  (33035, 0x10010000002000c0020008),
  (33045, 0x10010000002000c0020008),
  (33055, 0x10010000002000c0020008),
  (33065, 0x10010000002000c0020008),
  (33075, 0x10010000002000c0020008),
  (33085, 0x10010000002000c0020008),
  (33095, 0x10010000002000c0020008),
  (33105, 0x10010000002000c0020008),
  (33115, 0x10010000002000c0020008),
  (33125, 0x10010000002000c0020008),
  (33135, 0x10010000002000c0020008),
  (33145, 0x10010000002000c0020008),
  (33155, 0x10010000002000c0020008),
  (33165, 0x10010000002000c0020008),
  (33175, 0x10010000002000c0020008),
  (33185, 0x10010000002000c0020008),
  (33195, 0x10010000002000c0020008),
  (33205, 0x10010000002000c0020008),
  (33215, 0x10010000002000c0020008),
  (33225, 0x10010000002000c0020008),
  (33235, 0x10010000002000c0020008),
  (33245, 0x10010000002000c0020008),
  (33255, 0x10010000002000c0020008),
  (33265, 0x10010000002000c0020008),
  (33275, 0x10010000002000c0020008),
  (33285, 0x10010000002000c0020008),
  (33295, 0x10010000002000c0020008),
  (33305, 0x10010000002000c0020008),
  (33315, 0x10010000002000c0020008),
  (33325, 0x10010000002000c0020008),
  (33335, 0x10010000002000c0020008),
  (33345, 0x10010000002000c0020008),
  (33355, 0x10010000002000c0020008),
  (33365, 0x10010000002000c0020008),
  (33375, 0x10010000002000c0020008),
  (33385, 0x10010000002000c0020008),
  (33395, 0x10010000002000c0020008),
  (33405, 0x10010000002000c0020008),
  (33415, 0x10010000002000b0020007),
  (33425, 0x10000000002000b0020007),
  (33435, 0x10000000002000b0020007),
  (33445, 0x10000000002000b0020007),
  (33455, 0x10000000002000b0020007),
  (33465, 0x10000000002000b0020007),
  (33475, 0x10000000002000b0020007),
  (33485, 0x10000000002000b0020007),
  (33495, 0x10000000002000b0020007),
  (33505, 0x10000000002000b0020007),
  (33515, 0x10000000002000b0020007),
  (33525, 0x10000000002000b0020007),
  (33535, 0x10000000002000b0020007),
  (33545, 0x10000000002000b0020007),
  (33555, 0x10000000002000b0020007),
  (33565, 0x10000000002000b0020007),
  (33575, 0x10000000002000b0020007),
  (33585, 0x10000000002000b0020007),
  (33595, 0x10000000002000b0020007),
  (33605, 0x10000000002000b0020007)] = true := by
  decide +kernel

private theorem c6_207 : run g6 6 cl6 33615 [(33615, 0x10000000002000b0020007),
  (33625, 0x10000000002000b0020007),
  (33635, 0x10000000002000b0020007),
  (33645, 0x10000000002000b0020007),
  (33655, 0x10000000002000b0020007),
  (33665, 0x10000000002000b0020007),
  (33675, 0x10000000002000b0020007),
  (33685, 0x10000000002000b0020007),
  (33695, 0x10000000002000b0020007),
  (33705, 0x10000000002000b0020007),
  (33715, 0x10000000002000b0020007),
  (33725, 0x10000000002000b0020007),
  (33735, 0x10000000002000b0020007),
  (33745, 0x10000000002000b0020007),
  (33755, 0x10000000002000b0020007),
  (33765, 0x10000000002000b0020007),
  (33775, 0x10000000002000b0020007),
  (33785, 0x10000000002000b0020007),
  (33795, 0x10000000002000b0020007),
  (33805, 0x10000000002000b0020007),
  (33815, 0x10000000002000b0020007),
  (33825, 0x10000000002000b0020007),
  (33835, 0x10000000002000b0020007),
  (33845, 0x10000000002000b0020007),
  (33855, 0x10000000002000b0020007),
  (33865, 0x10000000002000b0020007),
  (33875, 0x10000000002000b0020007),
  (33885, 0x10000000002000b0020007),
  (33895, 0x10000000002000b0020007),
  (33905, 0x10000000002000b0020007),
  (33915, 0x10000000001000b0020007),
  (33925, 0x10000000001000b0020007),
  (33935, 0x10000000001000b0020007),
  (33945, 0x10000000001000b0020007),
  (33955, 0x10000000001000b0020007),
  (33965, 0x10000000001000b0020007),
  (33975, 0x10000000001000b0020007),
  (33985, 0x10000000001000b0020007),
  (33995, 0x10000000001000b0020007),
  (34005, 0x10000000002000a0020007),
  (34015, 0x10000000002000a0020007),
  (34025, 0x10000000002000a0020007),
  (34035, 0x10000000002000a0020007),
  (34045, 0x10000000002000a0020007),
  (34055, 0x10000000002000a0020007),
  (34065, 0x10000000002000a0020007),
  (34075, 0x10000000002000a0020007),
  (34085, 0x10000000002000a0020007),
  (34095, 0x10000000002000a0020007),
  (34105, 0x10000000002000a0020007),
  (34115, 0x10000000002000a0020007),
  (34125, 0x10000000002000a0010007),
  (34135, 0x10000000002000a0010007),
  (34145, 0x10000000002000a0010007),
  (34155, 0x10000000002000a0010007),
  (34165, 0x10000000002000a0010007),
  (34175, 0x10000000002000a0010007),
  (34185, 0x10000000002000a0010007),
  (34195, 0x10000000002000a0010007),
  (34205, 0x10000000002000a0010007),
  (34215, 0x10000000002000a0010007),
  (34225, 0x10000000002000a0010007),
  (34235, 0x10000000002000a0010007),
  (34245, 0x10000000002000a0010007)] = true := by
  decide +kernel

private theorem c6_208 : run g6 6 cl6 34255 [(34255, 0x10000000002000a0010007),
  (34265, 0x10000000002000a0010007),
  (34275, 0x10000000002000a0010007),
  (34285, 0x10000000002000a0010007),
  (34295, 0x10000000002000a0010007),
  (34305, 0x10000000002000a0010007),
  (34315, 0x10000000002000a0010007),
  (34325, 0x10000000002000a0020006),
  (34335, 0x10000000002000a0020006),
  (34345, 0x10000000002000a0020006),
  (34355, 0x10000000002000a0020006),
  (34365, 0x10000000002000a0020006),
  (34375, 0x10000000002000a0020006),
  (34385, 0x10000000002000a0020006),
  (34395, 0x10000000002000a0020006),
  (34405, 0x10000000002000a0020006),
  (34415, 0x10000000002000a0020006),
  (34425, 0x10000000002000a0020006),
  (34435, 0x10000000002000a0020006),
  (34445, 0x10000000002000a0020006),
  (34455, 0x10000000002000a0020006),
  (34465, 0x10000000001000a0020006),
  (34475, 0x10000000001000a0020006),
  (34485, 0x10000000001000a0020006),
  (34495, 0x10000000001000a0020006),
  (34505, 0x10000000001000a0020006),
  (34515, 0x10000000001000a0020006),
  (34525, 0x10000000001000a0020006),
  (34535, 0x10000000001000a0020006),
  (34545, 0x10000000001000a0020006),
  (34555, 0x10000000001000a0020006),
  (34565, 0x10000000001000a0020006),
  (34575, 0x10000000001000a0020006),
  (34585, 0x10000000001000a0020006),
  (34595, 0x10000000001000a0020006),
  (34605, 0x10000000001000a0020006),
  (34615, 0x10000000001000a0020006),
  (34625, 0x10000000001000a0020006),
  (34635, 0x10000000001000a0020006),
  (34645, 0x10000000001000a0020006),
  (34655, 0x1000000000200090020006),
  (34665, 0x10000000000000200090020006),
  (34675, 0x10000000000000200090020006),
  (34685, 0x10000000000000200090020006),
  (34695, 0x10000000000000200090020006),
  (34705, 0x10000000000000200090020006),
  (34715, 0x10000000000000200090020006),
  (34725, 0x10000000000000200090020006),
  (34735, 0x10000000000000200090020006),
  (34745, 0x10000000000000200090020006),
  (34755, 0x10000000000000200090020006),
  (34765, 0x10000000000000200090020006),
  (34775, 0x10000000000000200090020006),
  (34785, 0x10000000000000200090020006),
  (34795, 0x10000000000000200090020006),
  (34805, 0x10000000000000200090020006),
  (34815, 0x10000000000000200090020006),
  (34825, 0x10000000000000200090020006),
  (34835, 0x10000000000000200090020006),
  (34845, 0x10000000000000200090020006),
  (34855, 0x10000000000000200090020006),
  (34865, 0x10000000000000200090020006),
  (34875, 0x10000000000000200090020006),
  (34885, 0x10000000000000200090020006)] = true := by
  decide +kernel

private theorem c6_209 : run g6 6 cl6 34895 [(34895, 0x10000000000000200090020006),
  (34905, 0x10000000000000200090020006),
  (34915, 0x10000000000000200090020006),
  (34925, 0x10000000000000200090020006),
  (34935, 0x10000000000000200090020006),
  (34945, 0x10000000000000200090010006),
  (34955, 0x10000000000000200090010006),
  (34965, 0x10000000000000200090010006),
  (34975, 0x10000000000000200090010006),
  (34985, 0x10000000000000200090010006),
  (34995, 0x10000000000000200090010006),
  (35005, 0x10000000000000200090010006),
  (35015, 0x10000000000000200090010006),
  (35025, 0x10000000000000200090010006),
  (35035, 0x10000000000000200090010006),
  (35045, 0x10000000000000200090010006),
  (35055, 0x10000000000000200090010006),
  (35065, 0x10000000000000100090010006),
  (35075, 0x10000000000000100090010006),
  (35085, 0x10000000000000100090010006),
  (35095, 0x10000000000000100090010006),
  (35105, 0x10000000000000100090010006),
  (35115, 0x10000000000000100090010006),
  (35125, 0x10000000000000100090010006),
  (35135, 0x10000000000000100090010006),
  (35145, 0x10000000000000100090010006),
  (35155, 0x10000000000000100090010006),
  (35165, 0x10000000000000100090010006),
  (35175, 0x10000000000000100090010006),
  (35185, 0x10000000000000100090010006),
  (35195, 0x10000000000000100090010006),
  (35205, 0x10000000000000100090010006),
  (35215, 0x10000000000000100090010006),
  (35225, 0x10000000000000100090010006),
  (35235, 0x10000000000000100090010006),
  (35245, 0x10000000000000100090010006),
  (35255, 0x10000000000000100090010006),
  (35265, 0x10000000000000100090010006),
  (35275, 0x10000000000000100090010006),
  (35285, 0x10000000000000100090010006),
  (35295, 0x10000000000000100090010006),
  (35305, 0x10000000000000100090010006),
  (35315, 0x10000000000000100090010006),
  (35325, 0x10000000000000100090010006),
  (35335, 0x10000000000000100090010006),
  (35345, 0x10000000000000100090010006),
  (35355, 0x10000000000000100090010006),
  (35365, 0x10000000000000100090010006),
  (35375, 0x10000000000000100090010006),
  (35385, 0x10000000000000100090010006),
  (35395, 0x10000000000000200080020005),
  (35405, 0x10000000000000200080020005),
  (35415, 0x10000000000000200080020005),
  (35425, 0x10000000000000200080020005),
  (35435, 0x10000000000000200080020005),
  (35445, 0x10000000000000200080020005),
  (35455, 0x10000000000000200080020005),
  (35465, 0x10000000000000200080020005),
  (35475, 0x10000000000000200080020005),
  (35485, 0x10000000000000200080020005),
  (35495, 0x10000000000000200080020005),
  (35505, 0x10000000000000200080020005),
  (35515, 0x10000000000000200080020005),
  (35525, 0x10000000000000200080020005)] = true := by
  decide +kernel

private theorem c6_210 : run g6 6 cl6 35535 [(35535, 0x10000000000000200080020005),
  (35545, 0x10000000000000200080020005),
  (35555, 0x10000000000000200080020005),
  (35565, 0x10000000000000200080020005),
  (35575, 0x10000000000000200080020005),
  (35585, 0x10000000000000200080020005),
  (35595, 0x10000000000000200080020005),
  (35605, 0x10000000000000200080020005),
  (35615, 0x10000000000000200080020005),
  (35625, 0x10000000000000200080020005),
  (35635, 0x10000000000000200080020005),
  (35645, 0x10000000000000200080020005),
  (35655, 0x10000000000000200080020005),
  (35665, 0x10000000000000200080020005),
  (35675, 0x10000000000000200080020005),
  (35685, 0x10000000000000200080020005),
  (35695, 0x10000000000000200080020005),
  (35705, 0x10000000000000200080020005),
  (35715, 0x10000000000000200080020005),
  (35725, 0x10000000000000200080020005),
  (35735, 0x10000000000000200080020005),
  (35745, 0x100080020005),
  (35755, 0x100080020005),
  (35765, 0x100080020005),
  (35775, 0x100080020005),
  (35785, 0x100080020005),
  (35795, 0x100080020005),
  (35805, 0x100080020005),
  (35815, 0x100080020005),
  (35825, 0x100080020005),
  (35835, 0x100080020005),
  (35845, 0x100080020005),
  (35855, 0x100080020005),
  (35865, 0x100080020005),
  (35875, 0x100080020005),
  (35885, 0x100080010005),
  (35895, 0x100080010005),
  (35905, 0x100080010005),
  (35915, 0x100080010005),
  (35925, 0x100080010005),
  (35935, 0x100080010005),
  (35945, 0x100080010005),
  (35955, 0x100080010005),
  (35965, 0x100080010005),
  (35975, 0x100080010005),
  (35985, 0x100080010005),
  (35995, 0x100080010005),
  (36005, 0x100080010005),
  (36015, 0x100080010005),
  (36025, 0x100080010005),
  (36035, 0x100080010005),
  (36045, 0x100080010005),
  (36055, 0x100080010005),
  (36065, 0x100080010005),
  (36075, 0x100080010005),
  (36085, 0x100080010005),
  (36095, 0x100080010005),
  (36105, 0x100080010005),
  (36115, 0x100080010005),
  (36125, 0x100080010005),
  (36135, 0x100080010005),
  (36145, 0x100080010005),
  (36155, 0x100080010005),
  (36165, 0x100080010005)] = true := by
  decide +kernel

private theorem c6_211 : run g6 6 cl6 36175 [(36175, 0x100080010005),
  (36185, 0x100080010005),
  (36195, 0x100080010005),
  (36205, 0x100080010005),
  (36215, 0x100080010005),
  (36225, 0x100080010005),
  (36235, 0x100080010005),
  (36245, 0x200070010005),
  (36255, 0x200070010005),
  (36265, 0x200070010005),
  (36275, 0x200070010005),
  (36285, 0x200070010005),
  (36295, 0x200070010005),
  (36305, 0x200070010005),
  (36315, 0x200070010005),
  (36325, 0x200070010005),
  (36335, 0x200070010005),
  (36345, 0x200070010005),
  (36355, 0x200070010005),
  (36365, 0x200070010005),
  (36375, 0x200070010005),
  (36385, 0x200070010005),
  (36395, 0x200070010005),
  (36405, 0x200070010005),
  (36415, 0x200070010005),
  (36425, 0x200070010005),
  (36435, 0x200070010005),
  (36445, 0x200070010005),
  (36455, 0x200070010005),
  (36465, 0x200070010005),
  (36475, 0x200070010005),
  (36485, 0x200070010005),
  (36495, 0x200070010005),
  (36505, 0x100070010005),
  (36515, 0x100070010005),
  (36525, 0x100070010005),
  (36535, 0x100070010005),
  (36545, 0x100070010005),
  (36555, 0x100070010005),
  (36565, 0x100070010005),
  (36575, 0x100070010005),
  (36585, 0x100070010005),
  (36595, 0x100070010005),
  (36605, 0x100070010005),
  (36615, 0x100070010005),
  (36625, 0x100070010005),
  (36635, 0x100070010005),
  (36645, 0x100070010005),
  (36655, 0x100070010005),
  (36665, 0x100070010005),
  (36675, 0x100070010005),
  (36685, 0x100070010005),
  (36695, 0x100070010005),
  (36705, 0x100070010005),
  (36715, 0x100070020004),
  (36725, 0x100070020004),
  (36735, 0x100070020004),
  (36745, 0x100070020004),
  (36755, 0x100070020004),
  (36765, 0x100070020004),
  (36775, 0x100070020004),
  (36785, 0x100070020004),
  (36795, 0x100070020004),
  (36805, 0x100070020004)] = true := by
  decide +kernel

private theorem c6_212 : run g6 6 cl6 36815 [(36815, 0x100070020004),
  (36825, 0x100070020004),
  (36835, 0x100070020004),
  (36845, 0x100070020004),
  (36855, 0x100070020004),
  (36865, 0x100070020004),
  (36875, 0x100070020004),
  (36885, 0x100070020004),
  (36895, 0x100070020004),
  (36905, 0x100070020004),
  (36915, 0x100070020004),
  (36925, 0x100070020004),
  (36935, 0x100070020004),
  (36945, 0x100070020004),
  (36955, 0x100070020004),
  (36965, 0x100070020004),
  (36975, 0x100070020004),
  (36985, 0x100070020004),
  (36995, 0x100070020004),
  (37005, 0x100070020004),
  (37015, 0x100070010004),
  (37025, 0x100070010004),
  (37035, 0x100070010004),
  (37045, 0x100070010004),
  (37055, 0x100070010004),
  (37065, 0x100070010004),
  (37075, 0x100070010004),
  (37085, 0x100070010004),
  (37095, 0x100070010004),
  (37105, 0x100070010004),
  (37115, 0x100070010004),
  (37125, 0x100070010004),
  (37135, 0x100070010004),
  (37145, 0x100070010004),
  (37155, 0x100070010004),
  (37165, 0x100070010004),
  (37175, 0x100070010004),
  (37185, 0x100070010004),
  (37195, 0x100070010004),
  (37205, 0x100070010004),
  (37215, 0x100070010004),
  (37225, 0x200060010004),
  (37235, 0x200060010004),
  (37245, 0x200060010004),
  (37255, 0x200060010004),
  (37265, 0x200060010004),
  (37275, 0x200060010004),
  (37285, 0x200060010004),
  (37295, 0x200060010004),
  (37305, 0x200060010004),
  (37315, 0x200060010004),
  (37325, 0x200060010004),
  (37335, 0x200060010004),
  (37345, 0x200060010004),
  (37355, 0x200060010004),
  (37365, 0x200060010004),
  (37375, 0x100060010004),
  (37385, 0x100060010004),
  (37395, 0x100060010004),
  (37405, 0x100060010004),
  (37415, 0x100060010004),
  (37425, 0x100060010004),
  (37435, 0x100060010004),
  (37445, 0x100060010004)] = true := by
  decide +kernel

private theorem c6_213 : run g6 6 cl6 37455 [(37455, 0x100060010004),
  (37465, 0x100060010004),
  (37475, 0x100060010004),
  (37485, 0x100060010004),
  (37495, 0x100060010004),
  (37505, 0x100060010004),
  (37515, 0x100060010004),
  (37525, 0x100060010004),
  (37535, 0x100060010004),
  (37545, 0x100060010004),
  (37555, 0x100060010004),
  (37565, 0x100060010004),
  (37575, 0x100060010004),
  (37585, 0x100060010004),
  (37595, 0x100060010004),
  (37605, 0x100060010004),
  (37615, 0x100060010004),
  (37625, 0x100060010004),
  (37635, 0x100060010004),
  (37645, 0x100060010004),
  (37655, 0x100060010004),
  (37665, 0x100060010004),
  (37675, 0x100060010004),
  (37685, 0x100060010004),
  (37695, 0x100060010004),
  (37705, 0x100060010004),
  (37715, 0x100060010004),
  (37725, 0x100060010004),
  (37735, 0x100060010004),
  (37745, 0x100060010004),
  (37755, 0x100060010004),
  (37765, 0x100060010004),
  (37775, 0x100060010004),
  (37785, 0x100060010004),
  (37795, 0x100060010004),
  (37805, 0x100060010004),
  (37815, 0x100060010004),
  (37825, 0x100060010004),
  (37835, 0x100060010004),
  (37845, 0x100060010004),
  (37855, 0x100060010004),
  (37865, 0x100060010004),
  (37875, 0x100060010004),
  (37885, 0x100060010004),
  (37895, 0x100060010004),
  (37905, 0x100060010004),
  (37915, 0x100060010004),
  (37925, 0x100060010004),
  (37935, 0x100060010004),
  (37945, 0x100060010004),
  (37955, 0x100060010004),
  (37965, 0x100060010004),
  (37975, 0x100060010004),
  (37985, 0x100060010004),
  (37995, 0x100060010004),
  (38005, 0x100060010004),
  (38015, 0x100060010004),
  (38025, 0x100060010004),
  (38035, 0x100060010004),
  (38045, 0x100060010004),
  (38055, 0x100060010004),
  (38065, 0x100060010004),
  (38075, 0x100060010004),
  (38085, 0x100060010004)] = true := by
  decide +kernel

private theorem c6_214 : run g6 6 cl6 38095 [(38095, 0x100060010004),
  (38105, 0x100060010004),
  (38115, 0x100060010004),
  (38125, 0x100060010004),
  (38135, 0x100060010004),
  (38145, 0x100060010004),
  (38155, 0x100060010004),
  (38165, 0x100060010004),
  (38175, 0x100060010004),
  (38185, 0x100060010004),
  (38195, 0x100060010004),
  (38205, 0x100060010004),
  (38215, 0x100060010004),
  (38225, 0x100060010004),
  (38235, 0x100060010004),
  (38245, 0x100060010004),
  (38255, 0x100060010004),
  (38265, 0x100060010004),
  (38275, 0x100060010004),
  (38285, 0x100060010004),
  (38295, 0x100060010004),
  (38305, 0x100060010004),
  (38315, 0x100060010004),
  (38325, 0x100060010004),
  (38335, 0x100060010004),
  (38345, 0x100060010004),
  (38355, 0x100060010004),
  (38365, 0x100060010004),
  (38375, 0x100060010004),
  (38385, 0x100050010003),
  (38395, 0x100050010003),
  (38405, 0x100050010003),
  (38415, 0x100050010003),
  (38425, 0x100050010003),
  (38435, 0x100050010003),
  (38445, 0x100050010003),
  (38455, 0x100050010003),
  (38465, 0x100050010003),
  (38475, 0x100050010003),
  (38485, 0x100050010003),
  (38495, 0x100050010003),
  (38505, 0x100050010003),
  (38515, 0x100050010003),
  (38525, 0x100050010003),
  (38535, 0x100050010003),
  (38545, 0x100050010003),
  (38555, 0x100050010003),
  (38565, 0x100050010003),
  (38575, 0x100050010003),
  (38585, 0x100050010003),
  (38595, 0x100050010003),
  (38605, 0x100050010003),
  (38615, 0x100050010003),
  (38625, 0x100050010003),
  (38635, 0x100050010003),
  (38645, 0x100050010003),
  (38655, 0x100050010003),
  (38665, 0x100050010003),
  (38675, 0x100050010003),
  (38685, 0x100050010003),
  (38695, 0x100050010003),
  (38705, 0x100050010003),
  (38715, 0x100050010003),
  (38725, 0x100050010003)] = true := by
  decide +kernel

private theorem c6_215 : run g6 6 cl6 38735 [(38735, 0x100050010003),
  (38745, 0x100050010003),
  (38755, 0x100050010003),
  (38765, 0x100050010003),
  (38775, 0x100050010003),
  (38785, 0x100050010003),
  (38795, 0x100050010003),
  (38805, 0x100050010003),
  (38815, 0x100050010003),
  (38825, 0x100050010003),
  (38835, 0x100050010003),
  (38845, 0x100050010003),
  (38855, 0x100050010003),
  (38865, 0x100050010003),
  (38875, 0x100050010003),
  (38885, 0x100050010003),
  (38895, 0x100050010003),
  (38905, 0x100050010003),
  (38915, 0x100050010003),
  (38925, 0x100050010003),
  (38935, 0x100050010003),
  (38945, 0x100050010003),
  (38955, 0x100050010003),
  (38965, 0x100050010003),
  (38975, 0x100050010003),
  (38985, 0x100050010003),
  (38995, 0x100050010003),
  (39005, 0x100050010003),
  (39015, 0x100050010003),
  (39025, 0x100050010003),
  (39035, 0x100050010003),
  (39045, 0x100050010003),
  (39055, 0x100050010003),
  (39065, 0x100050010003),
  (39075, 0x100050010003),
  (39085, 0x100050010003),
  (39095, 0x100050010003),
  (39105, 0x100050010003),
  (39115, 0x100050010003),
  (39125, 0x100050010003),
  (39135, 0x100050010003),
  (39145, 0x100050010003),
  (39155, 0x100050010003),
  (39165, 0x100050010003),
  (39175, 0x100050010003),
  (39185, 0x100050010003),
  (39195, 0x100050010003),
  (39205, 0x100050010003),
  (39215, 0x100050010003),
  (39225, 0x100050010003),
  (39235, 0x100050010003),
  (39245, 0x100050010003),
  (39255, 0x100050010003),
  (39265, 0x100050010003),
  (39275, 0x100050010003),
  (39285, 0x100050010003),
  (39295, 0x100050010003),
  (39305, 0x100050010003),
  (39315, 0x100050010003),
  (39325, 0x100050010003),
  (39335, 0x100050010003),
  (39345, 0x100050010003),
  (39355, 0x100050010003),
  (39365, 0x100050010003)] = true := by
  decide +kernel

private theorem c6_216 : run g6 6 cl6 39375 [(39375, 0x100050010003),
  (39385, 0x100050010003),
  (39395, 0x100050010003),
  (39405, 0x100050010003),
  (39415, 0x100050010003),
  (39425, 0x100050010003),
  (39435, 0x100050010003),
  (39445, 0x100050010003),
  (39455, 0x100050010003),
  (39465, 0x100050010003),
  (39475, 0x100050010003),
  (39485, 0x100050010003),
  (39495, 0x100050010003),
  (39505, 0x100050010003),
  (39515, 0x100050010003),
  (39525, 0x100050010003),
  (39535, 0x100050010003),
  (39545, 0x100050010003),
  (39555, 0x100050010003),
  (39565, 0x100050010003),
  (39575, 0x100050010003),
  (39585, 0x50010003),
  (39595, 0x50010003),
  (39605, 0x50010003),
  (39615, 0x50010003),
  (39625, 0x50010003),
  (39635, 0x50010003),
  (39645, 0x50010003),
  (39655, 0x50010003),
  (39665, 0x50010003),
  (39675, 0x50010003),
  (39685, 0x50010003),
  (39695, 0x50010003),
  (39705, 0x50010003),
  (39715, 0x50010003),
  (39725, 0x50010003),
  (39735, 0x50010003),
  (39745, 0x50010003),
  (39755, 0x50010003),
  (39765, 0x50010003),
  (39775, 0x50010003),
  (39785, 0x50010003),
  (39795, 0x50010003),
  (39805, 0x50010003),
  (39815, 0x100040010003),
  (39825, 0x100040010003),
  (39835, 0x100040010003),
  (39845, 0x100040010003),
  (39855, 0x100040010003),
  (39865, 0x100040010003),
  (39875, 0x100040010003),
  (39885, 0x100040010003),
  (39895, 0x100040010003),
  (39905, 0x100040010003),
  (39915, 0x100040010003),
  (39925, 0x100040010003),
  (39935, 0x100040010003),
  (39945, 0x100040010003),
  (39955, 0x100040010003),
  (39965, 0x100040010003),
  (39975, 0x100040010003),
  (39985, 0x100040010003),
  (39995, 0x100040010003),
  (40005, 0x100040010003)] = true := by
  decide +kernel

private theorem c6_217 : run g6 6 cl6 40015 [(40015, 0x100040010003),
  (40025, 0x100040010003),
  (40035, 0x100040010003),
  (40045, 0x100040010003),
  (40055, 0x100040010003),
  (40065, 0x100040010003),
  (40075, 0x100040010003),
  (40085, 0x100040010003),
  (40095, 0x100040010003),
  (40105, 0x100040010003),
  (40115, 0x100040010003),
  (40125, 0x100040010003),
  (40135, 0x100040010003),
  (40145, 0x100040000003),
  (40155, 0x100040000003),
  (40165, 0x100040000003),
  (40175, 0x100040000003),
  (40185, 0x100040000003),
  (40195, 0x100040000003),
  (40205, 0x100040000003),
  (40215, 0x100040000003),
  (40225, 0x100040000003),
  (40235, 0x100040000003),
  (40245, 0x100040000003),
  (40255, 0x100040000003),
  (40265, 0x100040000003),
  (40275, 0x100040000003),
  (40285, 0x100040000003),
  (40295, 0x100040000003),
  (40305, 0x100040000003),
  (40315, 0x100040000003),
  (40325, 0x100040000003),
  (40335, 0x100040000003),
  (40345, 0x100040000003),
  (40355, 0x100040000003),
  (40365, 0x100040000003),
  (40375, 0x100040000003),
  (40385, 0x100040000003),
  (40395, 0x100040000003),
  (40405, 0x100040000003),
  (40415, 0x100040000003),
  (40425, 0x100040000003),
  (40435, 0x100040000003),
  (40445, 0x100040000003),
  (40455, 0x100040000003),
  (40465, 0x100040000003),
  (40475, 0x100040000003),
  (40485, 0x100040000003),
  (40495, 0x100040000003),
  (40505, 0x100040000003),
  (40515, 0x100040000003),
  (40525, 0x100040000003),
  (40535, 0x100040000003),
  (40545, 0x100040000003),
  (40555, 0x100040000003),
  (40565, 0x100040000003),
  (40575, 0x100040000003),
  (40585, 0x100040000003),
  (40595, 0x100040000003),
  (40605, 0x100040000003),
  (40615, 0x100040000003),
  (40625, 0x100040000003),
  (40635, 0x100040000003),
  (40645, 0x100040000003)] = true := by
  decide +kernel

private theorem c6_218 : run g6 6 cl6 40655 [(40655, 0x100040000003),
  (40665, 0x100040010002),
  (40675, 0x100040010002),
  (40685, 0x100040010002),
  (40695, 0x100040010002),
  (40705, 0x100040010002),
  (40715, 0x100040010002),
  (40725, 0x100040010002),
  (40735, 0x100040010002),
  (40745, 0x100040010002),
  (40755, 0x100040010002),
  (40765, 0x100040010002),
  (40775, 0x100040010002),
  (40785, 0x100040010002),
  (40795, 0x100040010002),
  (40805, 0x100040010002),
  (40815, 0x100040010002),
  (40825, 0x100040010002),
  (40835, 0x100040010002),
  (40845, 0x100040010002),
  (40855, 0x100040010002),
  (40865, 0x100040010002),
  (40875, 0x100040010002),
  (40885, 0x100040010002),
  (40895, 0x100040010002),
  (40905, 0x100040010002),
  (40915, 0x100040010002),
  (40925, 0x100040010002),
  (40935, 0x100040010002),
  (40945, 0x100040010002),
  (40955, 0x100040010002),
  (40965, 0x100040010002),
  (40975, 0x100040010002),
  (40985, 0x100040010002),
  (40995, 0x100040010002),
  (41005, 0x100040010002),
  (41015, 0x100040010002),
  (41025, 0x100040010002),
  (41035, 0x100040010002),
  (41045, 0x100040010002),
  (41055, 0x40010002),
  (41065, 0x40010002),
  (41075, 0x40010002),
  (41085, 0x40010002),
  (41095, 0x40010002),
  (41105, 0x40010002),
  (41115, 0x40010002),
  (41125, 0x40010002),
  (41135, 0x40010002),
  (41145, 0x40010002),
  (41155, 0x40010002),
  (41165, 0x40010002),
  (41175, 0x40010002),
  (41185, 0x40010002),
  (41195, 0x40010002),
  (41205, 0x40010002),
  (41215, 0x40010002),
  (41225, 0x40010002),
  (41235, 0x40010002),
  (41245, 0x40010002),
  (41255, 0x40010002),
  (41265, 0x40010002),
  (41275, 0x40010002),
  (41285, 0x40010002)] = true := by
  decide +kernel

private theorem c6_219 : run g6 6 cl6 41295 [(41295, 0x40010002),
  (41305, 0x40010002),
  (41315, 0x40010002),
  (41325, 0x40010002),
  (41335, 0x40010002),
  (41345, 0x40010002),
  (41355, 0x40010002),
  (41365, 0x40010002),
  (41375, 0x40010002),
  (41385, 0x40010002),
  (41395, 0x40010002),
  (41405, 0x40010002),
  (41415, 0x40010002),
  (41425, 0x40010002),
  (41435, 0x40010002),
  (41445, 0x40010002),
  (41455, 0x40010002),
  (41465, 0x40010002),
  (41475, 0x40010002),
  (41485, 0x40010002),
  (41495, 0x40010002),
  (41505, 0x40010002),
  (41515, 0x40010002),
  (41525, 0x40010002),
  (41535, 0x40010002),
  (41545, 0x40010002),
  (41555, 0x40010002),
  (41565, 0x40010002),
  (41575, 0x40010002),
  (41585, 0x40010002),
  (41595, 0x40010002),
  (41605, 0x40010002),
  (41615, 0x40010002),
  (41625, 0x40010002),
  (41635, 0x100030010002),
  (41645, 0x100030010002),
  (41655, 0x100030010002),
  (41665, 0x100030010002),
  (41675, 0x100030010002),
  (41685, 0x100030010002),
  (41695, 0x100030010002),
  (41705, 0x100030010002),
  (41715, 0x100030010002),
  (41725, 0x100030010002),
  (41735, 0x100030010002),
  (41745, 0x100030010002),
  (41755, 0x100030010002),
  (41765, 0x100030010002),
  (41775, 0x100030010002),
  (41785, 0x100030010002),
  (41795, 0x100030010002),
  (41805, 0x100030010002),
  (41815, 0x100030010002),
  (41825, 0x100030010002),
  (41835, 0x100030010002),
  (41845, 0x100030010002),
  (41855, 0x100030010002),
  (41865, 0x100030010002),
  (41875, 0x100030010002),
  (41885, 0x100030010002),
  (41895, 0x100030010002),
  (41905, 0x100030010002),
  (41915, 0x100030010002),
  (41925, 0x100030010002)] = true := by
  decide +kernel

private theorem c6_220 : run g6 6 cl6 41935 [(41935, 0x100030010002),
  (41945, 0x100030010002),
  (41955, 0x100030010002),
  (41965, 0x100030010002),
  (41975, 0x100030010002),
  (41985, 0x100030010002),
  (41995, 0x100030010002),
  (42005, 0x100030010002),
  (42015, 0x100030010002),
  (42025, 0x100030010002),
  (42035, 0x100030010002),
  (42045, 0x100030010002),
  (42055, 0x100030010002),
  (42065, 0x100030010002),
  (42075, 0x100030010002),
  (42085, 0x100030010002),
  (42095, 0x100030010002),
  (42105, 0x100030010002),
  (42115, 0x100030010002),
  (42125, 0x100030010002),
  (42135, 0x100030010002),
  (42145, 0x100030010002),
  (42155, 0x100030010002),
  (42165, 0x100030010002),
  (42175, 0x100030010002),
  (42185, 0x100030010002),
  (42195, 0x100030010002),
  (42205, 0x100030010002),
  (42215, 0x100030010002),
  (42225, 0x100030010002),
  (42235, 0x100030010002),
  (42245, 0x100030010002),
  (42255, 0x100030010002),
  (42265, 0x100030010002),
  (42275, 0x100030010002),
  (42285, 0x100030010002),
  (42295, 0x100030010002),
  (42305, 0x100030010002),
  (42315, 0x100030010002),
  (42325, 0x100030010002),
  (42335, 0x100030010002),
  (42345, 0x100030010002),
  (42355, 0x100030010002),
  (42365, 0x100030010002),
  (42375, 0x100030010002),
  (42385, 0x100030010002),
  (42395, 0x100030010002),
  (42405, 0x100030010002),
  (42415, 0x100030010002),
  (42425, 0x100030010002),
  (42435, 0x100030010002),
  (42445, 0x100030010002),
  (42455, 0x100030010002),
  (42465, 0x100030010002),
  (42475, 0x100030010002),
  (42485, 0x100030010002),
  (42495, 0x100030010002),
  (42505, 0x100030010002),
  (42515, 0x100030000002),
  (42525, 0x100030000002),
  (42535, 0x100030000002),
  (42545, 0x100030000002),
  (42555, 0x100030000002),
  (42565, 0x100030000002)] = true := by
  decide +kernel

private theorem c6_221 : run g6 6 cl6 42575 [(42575, 0x100030000002),
  (42585, 0x100030000002),
  (42595, 0x100030000002),
  (42605, 0x100030000002),
  (42615, 0x100030000002),
  (42625, 0x100030000002),
  (42635, 0x100030000002),
  (42645, 0x100030000002),
  (42655, 0x100030000002),
  (42665, 0x100030000002),
  (42675, 0x100030000002),
  (42685, 0x100030000002),
  (42695, 0x100030000002),
  (42705, 0x100030000002),
  (42715, 0x100030000002),
  (42725, 0x100030000002),
  (42735, 0x100030000002),
  (42745, 0x100030000002),
  (42755, 0x100030000002),
  (42765, 0x100030000002),
  (42775, 0x100030000002),
  (42785, 0x100030000002),
  (42795, 0x100030000002),
  (42805, 0x100030000002),
  (42815, 0x100030000002),
  (42825, 0x100030000002),
  (42835, 0x100030000002),
  (42845, 0x100030000002),
  (42855, 0x100030000002),
  (42865, 0x100030000002),
  (42875, 0x100030000002),
  (42885, 0x100030000002),
  (42895, 0x100030000002),
  (42905, 0x100030000002),
  (42915, 0x100030000002),
  (42925, 0x100030000002),
  (42935, 0x30000002),
  (42945, 0x30000002),
  (42955, 0x30000002),
  (42965, 0x30000002),
  (42975, 0x30000002),
  (42985, 0x30000002),
  (42995, 0x30000002),
  (43005, 0x30000002),
  (43015, 0x30000002),
  (43025, 0x30000002),
  (43035, 0x30000002),
  (43045, 0x30000002),
  (43055, 0x30000002),
  (43065, 0x30000002),
  (43075, 0x30000002),
  (43085, 0x30000002),
  (43095, 0x30000002),
  (43105, 0x30000002),
  (43115, 0x30000002),
  (43125, 0x30000002),
  (43135, 0x30000002),
  (43145, 0x30000002),
  (43155, 0x30000002),
  (43165, 0x30000002),
  (43175, 0x30000002),
  (43185, 0x30000002),
  (43195, 0x30000002),
  (43205, 0x30000002)] = true := by
  decide +kernel

private theorem c6_222 : run g6 6 cl6 43215 [(43215, 0x30000002),
  (43225, 0x30000002),
  (43235, 0x30000002),
  (43245, 0x30000002),
  (43255, 0x30000002),
  (43265, 0x30000002),
  (43275, 0x30000002),
  (43285, 0x30000002),
  (43295, 0x30000002),
  (43305, 0x30000002),
  (43315, 0x30000002),
  (43325, 0x30000002),
  (43335, 0x30000002),
  (43345, 0x30000002),
  (43355, 0x30000002),
  (43365, 0x30000002),
  (43375, 0x30000002),
  (43385, 0x30000002),
  (43395, 0x30000002),
  (43405, 0x30000002),
  (43415, 0x30000002),
  (43425, 0x30000002),
  (43435, 0x30000002),
  (43445, 0x30000002),
  (43455, 0x30000002),
  (43465, 0x30000002),
  (43475, 0x30000002),
  (43485, 0x30000002),
  (43495, 0x30000002),
  (43505, 0x30000002),
  (43515, 0x30000002),
  (43525, 0x30000002),
  (43535, 0x30000002),
  (43545, 0x30000002),
  (43555, 0x30000002),
  (43565, 0x30000002),
  (43575, 0x30000002),
  (43585, 0x30000002),
  (43595, 0x30000002),
  (43605, 0x30000002),
  (43615, 0x30000002),
  (43625, 0x30000002),
  (43635, 0x30000002),
  (43645, 0x30000002),
  (43655, 0x30000002),
  (43665, 0x30000002),
  (43675, 0x30000002),
  (43685, 0x30000002),
  (43695, 0x30000002),
  (43705, 0x30000002),
  (43715, 0x30000002),
  (43725, 0x30000002),
  (43735, 0x30000002),
  (43745, 0x30000002),
  (43755, 0x30000002),
  (43765, 0x30000002),
  (43775, 0x30000002),
  (43785, 0x30000002),
  (43795, 0x30000002),
  (43805, 0x30000002),
  (43815, 0x30000002),
  (43825, 0x30000002),
  (43835, 0x30000002),
  (43845, 0x30000002)] = true := by
  decide +kernel

private theorem c6_223 : run g6 6 cl6 43855 [(43855, 0x30000002),
  (43865, 0x30000002),
  (43875, 0x30000002),
  (43885, 0x30000002),
  (43895, 0x30000002),
  (43905, 0x30000002),
  (43915, 0x30000002),
  (43925, 0x30000002),
  (43935, 0x30000002),
  (43945, 0x30000002),
  (43955, 0x30000002),
  (43965, 0x30000002),
  (43975, 0x30000002),
  (43985, 0x30000002),
  (43995, 0x30000002),
  (44005, 0x30000002),
  (44015, 0x30000002),
  (44025, 0x30000002),
  (44035, 0x30000002),
  (44045, 0x30000002),
  (44055, 0x30000002),
  (44065, 0x30000002),
  (44075, 0x30000002),
  (44085, 0x30000002),
  (44095, 0x100020010001),
  (44105, 0x100020010001),
  (44115, 0x100020010001),
  (44125, 0x100020010001),
  (44135, 0x100020010001),
  (44145, 0x100020010001),
  (44155, 0x100020010001),
  (44165, 0x100020010001),
  (44175, 0x100020010001),
  (44185, 0x100020010001),
  (44195, 0x100020010001),
  (44205, 0x100020010001),
  (44215, 0x100020010001),
  (44225, 0x100020010001),
  (44235, 0x100020010001),
  (44245, 0x100020010001),
  (44255, 0x100020010001),
  (44265, 0x100020010001),
  (44275, 0x100020010001),
  (44285, 0x100020010001),
  (44295, 0x100020010001),
  (44305, 0x100020010001),
  (44315, 0x100020010001),
  (44325, 0x100020010001),
  (44335, 0x100020010001),
  (44345, 0x100020010001),
  (44355, 0x100020010001),
  (44365, 0x100020010001),
  (44375, 0x100020010001),
  (44385, 0x100020010001),
  (44395, 0x100020010001),
  (44405, 0x100020010001),
  (44415, 0x100020010001),
  (44425, 0x100020010001),
  (44435, 0x100020010001),
  (44445, 0x100020010001),
  (44455, 0x100020010001),
  (44465, 0x100020010001),
  (44475, 0x100020010001),
  (44485, 0x100020010001)] = true := by
  decide +kernel

private theorem c6_224 : run g6 6 cl6 44495 [(44495, 0x100020010001),
  (44505, 0x100020010001),
  (44515, 0x100020010001),
  (44525, 0x100020010001),
  (44535, 0x100020010001),
  (44545, 0x100020010001),
  (44555, 0x100020010001),
  (44565, 0x100020010001),
  (44575, 0x100020010001),
  (44585, 0x100020010001),
  (44595, 0x100020010001),
  (44605, 0x100020010001),
  (44615, 0x100020010001),
  (44625, 0x100020010001),
  (44635, 0x100020010001),
  (44645, 0x100020010001),
  (44655, 0x100020010001),
  (44665, 0x100020010001),
  (44675, 0x100020010001),
  (44685, 0x100020010001),
  (44695, 0x100020010001),
  (44705, 0x100020010001),
  (44715, 0x100020010001),
  (44725, 0x100020010001),
  (44735, 0x100020010001),
  (44745, 0x100020010001),
  (44755, 0x100020010001),
  (44765, 0x100020010001),
  (44775, 0x100020010001),
  (44785, 0x100020010001),
  (44795, 0x100020010001),
  (44805, 0x100020010001),
  (44815, 0x100020010001),
  (44825, 0x100020010001),
  (44835, 0x100020010001),
  (44845, 0x100020010001),
  (44855, 0x100020010001),
  (44865, 0x100020010001),
  (44875, 0x100020010001),
  (44885, 0x100020010001),
  (44895, 0x100020010001),
  (44905, 0x100020010001),
  (44915, 0x100020010001),
  (44925, 0x100020010001),
  (44935, 0x100020010001),
  (44945, 0x100020010001),
  (44955, 0x100020010001),
  (44965, 0x100020010001),
  (44975, 0x100020010001),
  (44985, 0x100020010001),
  (44995, 0x100020010001),
  (45005, 0x100020010001),
  (45015, 0x100020010001),
  (45025, 0x100020010001),
  (45035, 0x100020010001),
  (45045, 0x100020010001),
  (45055, 0x100020010001),
  (45065, 0x100020010001),
  (45075, 0x100020010001),
  (45085, 0x100020010001),
  (45095, 0x100020010001),
  (45105, 0x100020010001),
  (45115, 0x100020010001),
  (45125, 0x100020010001)] = true := by
  decide +kernel

private theorem c6_225 : run g6 6 cl6 45135 [(45135, 0x100020010001),
  (45145, 0x100020010001),
  (45155, 0x100020010001),
  (45165, 0x100020010001),
  (45175, 0x100020010001),
  (45185, 0x100020010001),
  (45195, 0x100020010001),
  (45205, 0x100020010001),
  (45215, 0x100020010001),
  (45225, 0x100020010001),
  (45235, 0x100020010001),
  (45245, 0x100020010001),
  (45255, 0x100020010001),
  (45265, 0x100020010001),
  (45275, 0x100020010001),
  (45285, 0x100020010001),
  (45295, 0x100020010001),
  (45305, 0x100020010001),
  (45315, 0x100020010001),
  (45325, 0x100020010001),
  (45335, 0x100020010001),
  (45345, 0x100020010001),
  (45355, 0x100020010001),
  (45365, 0x100020010001),
  (45375, 0x100020010001),
  (45385, 0x100020010001),
  (45395, 0x100020010001),
  (45405, 0x100020010001),
  (45415, 0x100020010001),
  (45425, 0x100020010001),
  (45435, 0x100020010001),
  (45445, 0x100020010001),
  (45455, 0x100020010001),
  (45465, 0x100020010001),
  (45475, 0x20010001),
  (45485, 0x20010001),
  (45495, 0x20010001),
  (45505, 0x20010001),
  (45515, 0x20010001),
  (45525, 0x20010001),
  (45535, 0x20010001),
  (45545, 0x20010001),
  (45555, 0x20010001),
  (45565, 0x20010001),
  (45575, 0x20010001),
  (45585, 0x20010001),
  (45595, 0x20010001),
  (45605, 0x20010001),
  (45615, 0x20010001),
  (45625, 0x20010001),
  (45635, 0x20010001),
  (45645, 0x20010001),
  (45655, 0x20010001),
  (45665, 0x20010001),
  (45675, 0x20010001),
  (45685, 0x20010001),
  (45695, 0x20010001),
  (45705, 0x20010001),
  (45715, 0x20010001),
  (45725, 0x20010001),
  (45735, 0x20010001),
  (45745, 0x20010001),
  (45755, 0x20010001),
  (45765, 0x20010001)] = true := by
  decide +kernel

private theorem c6_226 : run g6 6 cl6 45775 [(45775, 0x20010001),
  (45785, 0x20010001),
  (45795, 0x20010001),
  (45805, 0x20010001),
  (45815, 0x20010001),
  (45825, 0x20010001),
  (45835, 0x20010001),
  (45845, 0x20010001),
  (45855, 0x20010001),
  (45865, 0x20010001),
  (45875, 0x20010001),
  (45885, 0x20010001),
  (45895, 0x20010001),
  (45905, 0x20010001),
  (45915, 0x20010001),
  (45925, 0x20010001),
  (45935, 0x20010001),
  (45945, 0x20010001),
  (45955, 0x20010001),
  (45965, 0x20010001),
  (45975, 0x20010001),
  (45985, 0x20010001),
  (45995, 0x20010001),
  (46005, 0x20010001),
  (46015, 0x20010001),
  (46025, 0x20010001),
  (46035, 0x20010001),
  (46045, 0x20010001),
  (46055, 0x20010001),
  (46065, 0x20010001),
  (46075, 0x20010001),
  (46085, 0x20010001),
  (46095, 0x20010001),
  (46105, 0x20000001),
  (46115, 0x20000001),
  (46125, 0x20000001),
  (46135, 0x20000001),
  (46145, 0x20000001),
  (46155, 0x20000001),
  (46165, 0x20000001),
  (46175, 0x20000001),
  (46185, 0x20000001),
  (46195, 0x20000001),
  (46205, 0x20000001),
  (46215, 0x20000001),
  (46225, 0x20000001),
  (46235, 0x20000001),
  (46245, 0x20000001),
  (46255, 0x20000001),
  (46265, 0x20000001),
  (46275, 0x20000001),
  (46285, 0x20000001),
  (46295, 0x20000001),
  (46305, 0x20000001),
  (46315, 0x20000001),
  (46325, 0x20000001),
  (46335, 0x20000001),
  (46345, 0x20000001),
  (46355, 0x20000001),
  (46365, 0x20000001),
  (46375, 0x20000001),
  (46385, 0x20000001),
  (46395, 0x20000001),
  (46405, 0x20000001)] = true := by
  decide +kernel

private theorem c6_227 : run g6 6 cl6 46415 [(46415, 0x20000001),
  (46425, 0x20000001),
  (46435, 0x20000001),
  (46445, 0x20000001),
  (46455, 0x20000001),
  (46465, 0x20000001),
  (46475, 0x20000001),
  (46485, 0x20000001),
  (46495, 0x20000001),
  (46505, 0x20000001),
  (46515, 0x20000001),
  (46525, 0x20000001),
  (46535, 0x20000001),
  (46545, 0x20000001),
  (46555, 0x20000001),
  (46565, 0x20000001),
  (46575, 0x20000001),
  (46585, 0x20000001),
  (46595, 0x20000001),
  (46605, 0x20000001),
  (46615, 0x20000001),
  (46625, 0x20000001),
  (46635, 0x20000001),
  (46645, 0x20000001),
  (46655, 0x20000001),
  (46665, 0x20000001),
  (46675, 0x20000001),
  (46685, 0x20000001),
  (46695, 0x20000001),
  (46705, 0x20000001),
  (46715, 0x20000001),
  (46725, 0x20000001),
  (46735, 0x20000001),
  (46745, 0x20000001),
  (46755, 0x20000001),
  (46765, 0x20000001),
  (46775, 0x20000001),
  (46785, 0x20000001),
  (46795, 0x20000001),
  (46805, 0x20000001),
  (46815, 0x20000001),
  (46825, 0x20000001),
  (46835, 0x20000001),
  (46845, 0x20000001),
  (46855, 0x20000001),
  (46865, 0x20000001),
  (46875, 0x20000001),
  (46885, 0x20000001),
  (46895, 0x20000001),
  (46905, 0x20000001),
  (46915, 0x20000001),
  (46925, 0x20000001),
  (46935, 0x20000001),
  (46945, 0x20000001),
  (46955, 0x20000001),
  (46965, 0x20000001),
  (46975, 0x20000001),
  (46985, 0x20000001),
  (46995, 0x20000001),
  (47005, 0x20000001),
  (47015, 0x20000001),
  (47025, 0x20000001),
  (47035, 0x20000001),
  (47045, 0x20000001)] = true := by
  decide +kernel

private theorem c6_228 : run g6 6 cl6 47055 [(47055, 0x20000001),
  (47065, 0x20000001),
  (47075, 0x20000001),
  (47085, 0x20000001),
  (47095, 0x20000001),
  (47105, 0x20000001),
  (47115, 0x20000001),
  (47125, 0x20000001),
  (47135, 0x20000001),
  (47145, 0x20000001),
  (47155, 0x20000001),
  (47165, 0x20000001),
  (47175, 0x20000001),
  (47185, 0x20000001),
  (47195, 0x20000001),
  (47205, 0x20000001),
  (47215, 0x20000001),
  (47225, 0x20000001),
  (47235, 0x20000001),
  (47245, 0x20000001),
  (47255, 0x20000001),
  (47265, 0x20000001),
  (47275, 0x20000001),
  (47285, 0x20000001),
  (47295, 0x20000001),
  (47305, 0x20000001),
  (47315, 0x20000001),
  (47325, 0x20000001),
  (47335, 0x20000001),
  (47345, 0x20000001),
  (47355, 0x20000001),
  (47365, 0x20000001),
  (47375, 0x20000001),
  (47385, 0x20000001),
  (47395, 0x20000001),
  (47405, 0x20000001),
  (47415, 0x20000001),
  (47425, 0x20000001),
  (47435, 0x20000001),
  (47445, 0x20000001),
  (47455, 0x20000001),
  (47465, 0x20000001),
  (47475, 0x20000001),
  (47485, 0x20000001),
  (47495, 0x20000001),
  (47505, 0x20000001),
  (47515, 0x20000001),
  (47525, 0x20000001),
  (47535, 0x20000001),
  (47545, 0x20000001),
  (47555, 0x20000001),
  (47565, 0x20000001),
  (47575, 0x20000001),
  (47585, 0x20000001),
  (47595, 0x20000001),
  (47605, 0x20000001),
  (47615, 0x20000001),
  (47625, 0x20000001),
  (47635, 0x20000001),
  (47645, 0x20000001),
  (47655, 0x20000001),
  (47665, 0x20000001),
  (47675, 0x20000001),
  (47685, 0x20000001)] = true := by
  decide +kernel

private theorem c6_229 : run g6 6 cl6 47695 [(47695, 0x20000001),
  (47705, 0x20000001),
  (47715, 0x20000001),
  (47725, 0x20000001),
  (47735, 0x20000001),
  (47745, 0x20000001),
  (47755, 0x20000001),
  (47765, 0x20000001),
  (47775, 0x20000001),
  (47785, 0x20000001),
  (47795, 0x20000001),
  (47805, 0x20000001),
  (47815, 0x20000001),
  (47825, 0x100010000001),
  (47835, 0x100010000001),
  (47845, 0x100010000001),
  (47855, 0x100010000001),
  (47865, 0x100010000001),
  (47875, 0x100010000001),
  (47885, 0x100010000001),
  (47895, 0x100010000001),
  (47905, 0x100010000001),
  (47915, 0x100010000001),
  (47925, 0x100010000001),
  (47935, 0x100010000001),
  (47945, 0x100010000001),
  (47955, 0x100010000001),
  (47965, 0x100010000001),
  (47975, 0x100010000001),
  (47985, 0x100010000001),
  (47995, 0x100010000001),
  (48005, 0x100010000001),
  (48015, 0x100010000001),
  (48025, 0x100010000001),
  (48035, 0x100010000001),
  (48045, 0x100010000001),
  (48055, 0x100010000001),
  (48065, 0x100010000001),
  (48075, 0x100010000001),
  (48085, 0x100010000001),
  (48095, 0x100010000001),
  (48105, 0x100010000001),
  (48115, 0x100010000001),
  (48125, 0x100010000001),
  (48135, 0x100010000001),
  (48145, 0x100010000001),
  (48155, 0x100010000001),
  (48165, 0x100010000001),
  (48175, 0x100010000001),
  (48185, 0x100010000001),
  (48195, 0x100010000001),
  (48205, 0x100010000001),
  (48215, 0x100010000001),
  (48225, 0x100010000001),
  (48235, 0x100010000001),
  (48245, 0x100010000001),
  (48255, 0x100010000001),
  (48265, 0x100010000001),
  (48275, 0x100010000001),
  (48285, 0x100010000001),
  (48295, 0x100010000001),
  (48305, 0x100010000001),
  (48315, 0x100010000001),
  (48325, 0x100010000001)] = true := by
  decide +kernel

private theorem c6_230 : run g6 6 cl6 48335 [(48335, 0x100010000001),
  (48345, 0x100010000001),
  (48355, 0x100010000001),
  (48365, 0x100010000001),
  (48375, 0x100010000001),
  (48385, 0x100010000001),
  (48395, 0x100010000001),
  (48405, 0x100010000001),
  (48415, 0x100010000001),
  (48425, 0x100010000001),
  (48435, 0x100010000001),
  (48445, 0x100010000001),
  (48455, 0x100010000001),
  (48465, 0x100010000001),
  (48475, 0x100010000001),
  (48485, 0x100010000001),
  (48495, 0x100010000001),
  (48505, 0x100010000001),
  (48515, 0x100010000001),
  (48525, 0x100010000001),
  (48535, 0x100010000001),
  (48545, 0x100010000001),
  (48555, 0x100010000001),
  (48565, 0x100010000001),
  (48575, 0x100010000001),
  (48585, 0x100010000001),
  (48595, 0x100010000001),
  (48605, 0x100010000001),
  (48615, 0x100010000001),
  (48625, 0x100010000001),
  (48635, 0x100010000001),
  (48645, 0x100010000001),
  (48655, 0x100010000001),
  (48665, 0x100010000001),
  (48675, 0x100010000001),
  (48685, 0x100010000001),
  (48695, 0x100010000001),
  (48705, 0x100010000001),
  (48715, 0x100010000001),
  (48725, 0x100010000001),
  (48735, 0x100010000001),
  (48745, 0x100010000001),
  (48755, 0x100010000001),
  (48765, 0x100010000001),
  (48775, 0x100010000001),
  (48785, 0x100010000001),
  (48795, 0x100010000001),
  (48805, 0x100010000001),
  (48815, 0x100010000001),
  (48825, 0x100010000001),
  (48835, 0x100010000001),
  (48845, 0x100010000001),
  (48855, 0x100010000001),
  (48865, 0x100010000001),
  (48875, 0x100010000001),
  (48885, 0x100010000001),
  (48895, 0x100010000001),
  (48905, 0x100010000001),
  (48915, 0x100010000001),
  (48925, 0x100010000001),
  (48935, 0x100010000001),
  (48945, 0x100010000001),
  (48955, 0x100010000001),
  (48965, 0x100010000001)] = true := by
  decide +kernel

private theorem c6_231 : run g6 6 cl6 48975 [(48975, 0x100010000001),
  (48985, 0x100010000001),
  (48995, 0x100010000001),
  (49005, 0x100010000001),
  (49015, 0x100010000001),
  (49025, 0x100010000001),
  (49035, 0x100010000001),
  (49045, 0x100010000001),
  (49055, 0x100010000001),
  (49065, 0x100010000001),
  (49075, 0x100010000001),
  (49085, 0x100010000001),
  (49095, 0x100010000001),
  (49105, 0x100010000001),
  (49115, 0x100010000001),
  (49125, 0x100010000001),
  (49135, 0x100010000001),
  (49145, 0x100010000001),
  (49155, 0x100010000001),
  (49165, 0x100010000001),
  (49175, 0x100010000001),
  (49185, 0x100010000001),
  (49195, 0x100010000001),
  (49205, 0x100010000001),
  (49215, 0x100010000001),
  (49225, 0x100010000001),
  (49235, 0x100010000001),
  (49245, 0x100010000001),
  (49255, 0x100010000001),
  (49265, 0x100010000001),
  (49275, 0x100010000001),
  (49285, 0x100010000001),
  (49295, 0x100010000001),
  (49305, 0x100010000001),
  (49315, 0x10000001),
  (49325, 0x10000001),
  (49335, 0x10000001),
  (49345, 0x10000001),
  (49355, 0x10000001),
  (49365, 0x10000001),
  (49375, 0x10000001),
  (49385, 0x10000001),
  (49395, 0x10000001),
  (49405, 0x10000001),
  (49415, 0x10000001),
  (49425, 0x10000001),
  (49435, 0x10000001),
  (49445, 0x10000001),
  (49455, 0x10000001),
  (49465, 0x10000001),
  (49475, 0x10000001),
  (49485, 0x10000001),
  (49495, 0x10000001),
  (49505, 0x10000001),
  (49515, 0x10000001),
  (49525, 0x10000001),
  (49535, 0x10000001),
  (49545, 0x10000001),
  (49555, 0x10000001),
  (49565, 0x10000001),
  (49575, 0x10000001),
  (49585, 0x10000001),
  (49595, 0x10000001),
  (49605, 0x10000001)] = true := by
  decide +kernel

private theorem c6_232 : run g6 6 cl6 49615 [(49615, 0x10000001),
  (49625, 0x10000001),
  (49635, 0x10000001),
  (49645, 0x10000001),
  (49655, 0x10000001),
  (49665, 0x10000001),
  (49675, 0x10000001),
  (49685, 0x10000001),
  (49695, 0x10000001),
  (49705, 0x10000001),
  (49715, 0x10000001),
  (49725, 0x10000001),
  (49735, 0x10000001),
  (49745, 0x10000001),
  (49755, 0x10000001),
  (49765, 0x10000001),
  (49775, 0x10000001),
  (49785, 0x10000001),
  (49795, 0x10000001),
  (49805, 0x10000001),
  (49815, 0x10000001),
  (49825, 0x10000001),
  (49835, 0x10000001),
  (49845, 0x10000001),
  (49855, 0x10000001),
  (49865, 0x10000001),
  (49875, 0x10000001),
  (49885, 0x10000001),
  (49895, 0x10000001),
  (49905, 0x10000001),
  (49915, 0x10000001),
  (49925, 0x10000001),
  (49935, 0x10000001),
  (49945, 0x10000001),
  (49955, 0x10000001),
  (49965, 0x10000001),
  (49975, 0x10000001),
  (49985, 0x10000001),
  (49995, 0x10000001),
  (50005, 0x10000001),
  (50015, 0x10000001),
  (50025, 0x10000001),
  (50035, 0x10000001),
  (50045, 0x10000001),
  (50055, 0x10000001),
  (50065, 0x10000001),
  (50075, 0x10000001),
  (50085, 0x10000001),
  (50095, 0x10000001),
  (50105, 0x10000001),
  (50115, 0x10000001),
  (50125, 0x10000001),
  (50135, 0x10000001),
  (50145, 0x10000001),
  (50155, 0x10000001),
  (50165, 0x10000001),
  (50175, 0x10000001),
  (50185, 0x10000001),
  (50195, 0x10000001),
  (50205, 0x10000001),
  (50215, 0x10000001),
  (50225, 0x10000001),
  (50235, 0x10000001),
  (50245, 0x10000001)] = true := by
  decide +kernel

private theorem c6_233 : run g6 6 cl6 50255 [(50255, 0x10000001),
  (50265, 0x10000001),
  (50275, 0x10000001),
  (50285, 0x10000001),
  (50295, 0x10000001),
  (50305, 0x10000001),
  (50315, 0x10000001),
  (50325, 0x10000001),
  (50335, 0x10000001),
  (50345, 0x10000001),
  (50355, 0x10000001),
  (50365, 0x10000001),
  (50375, 0x10000001),
  (50385, 0x10000001),
  (50395, 0x10000001),
  (50405, 0x10000001),
  (50415, 0x10000001),
  (50425, 0x10000001),
  (50435, 0x10000001),
  (50445, 0x10000001),
  (50455, 0x10000001),
  (50465, 0x10000001),
  (50475, 0x10000001),
  (50485, 0x10000001),
  (50495, 0x10000001),
  (50505, 0x10000001),
  (50515, 0x10000001),
  (50525, 0x10000001),
  (50535, 0x10000001),
  (50545, 0x10000001),
  (50555, 0x10000001),
  (50565, 0x10000001),
  (50575, 0x10000001),
  (50585, 0x10000001),
  (50595, 0x10000001),
  (50605, 0x10000001),
  (50615, 0x10000001),
  (50625, 0x10000001),
  (50635, 0x10000001),
  (50645, 0x10000001),
  (50655, 0x10010000),
  (50665, 0x10010000),
  (50675, 0x10010000),
  (50685, 0x10010000),
  (50695, 0x10010000),
  (50705, 0x10010000),
  (50715, 0x10010000),
  (50725, 0x10010000),
  (50735, 0x10010000),
  (50745, 0x10010000),
  (50755, 0x10010000),
  (50765, 0x10010000),
  (50775, 0x10010000),
  (50785, 0x10010000),
  (50795, 0x10010000),
  (50805, 0x10010000),
  (50815, 0x10010000),
  (50825, 0x10010000),
  (50835, 0x10010000),
  (50845, 0x10010000),
  (50855, 0x10010000),
  (50865, 0x10010000),
  (50875, 0x10010000),
  (50885, 0x10010000)] = true := by
  decide +kernel

private theorem c6_234 : run g6 6 cl6 50895 [(50895, 0x10010000),
  (50905, 0x10010000),
  (50915, 0x10010000),
  (50925, 0x10010000),
  (50935, 0x10010000),
  (50945, 0x10010000),
  (50955, 0x10010000),
  (50965, 0x10010000),
  (50975, 0x10010000),
  (50985, 0x10010000),
  (50995, 0x10010000),
  (51005, 0x10010000),
  (51015, 0x10010000),
  (51025, 0x10010000),
  (51035, 0x10010000),
  (51045, 0x10010000),
  (51055, 0x10010000),
  (51065, 0x10010000),
  (51075, 0x10010000),
  (51085, 0x10010000),
  (51095, 0x10010000),
  (51105, 0x10010000),
  (51115, 0x10010000),
  (51125, 0x10010000),
  (51135, 0x10010000),
  (51145, 0x10010000),
  (51155, 0x10010000),
  (51165, 0x10010000),
  (51175, 0x10010000),
  (51185, 0x10010000),
  (51195, 0x10010000),
  (51205, 0x10010000),
  (51215, 0x10010000),
  (51225, 0x10010000),
  (51235, 0x10010000),
  (51245, 0x10010000),
  (51255, 0x10010000),
  (51265, 0x10010000),
  (51275, 0x10010000),
  (51285, 0x10010000),
  (51295, 0x10010000),
  (51305, 0x10010000),
  (51315, 0x10010000),
  (51325, 0x10010000),
  (51335, 0x10010000),
  (51345, 0x10010000),
  (51355, 0x10010000),
  (51365, 0x10010000),
  (51375, 0x10010000),
  (51385, 0x10010000),
  (51395, 0x10010000),
  (51405, 0x10010000),
  (51415, 0x10010000),
  (51425, 0x10010000),
  (51435, 0x10010000),
  (51445, 0x10010000),
  (51455, 0x10010000),
  (51465, 0x10010000),
  (51475, 0x10010000),
  (51485, 0x10010000),
  (51495, 0x10010000),
  (51505, 0x10010000),
  (51515, 0x10010000),
  (51525, 0x10010000)] = true := by
  decide +kernel

private theorem c6_235 : run g6 6 cl6 51535 [(51535, 0x10010000),
  (51545, 0x10010000),
  (51555, 0x10010000),
  (51565, 0x10010000),
  (51575, 0x10010000),
  (51585, 0x10010000),
  (51595, 0x10010000),
  (51605, 0x10010000),
  (51615, 0x10010000),
  (51625, 0x10010000),
  (51635, 0x10010000),
  (51645, 0x10010000),
  (51655, 0x10010000),
  (51665, 0x10010000),
  (51675, 0x10010000),
  (51685, 0x10010000),
  (51695, 0x10010000),
  (51705, 0x10010000),
  (51715, 0x10010000),
  (51725, 0x10010000),
  (51735, 0x10010000),
  (51745, 0x10010000),
  (51755, 0x10010000),
  (51765, 0x10010000),
  (51775, 0x10010000),
  (51785, 0x10010000),
  (51795, 0x10010000),
  (51805, 0x10010000),
  (51815, 0x10010000),
  (51825, 0x10010000),
  (51835, 0x10010000),
  (51845, 0x10010000),
  (51855, 0x10010000),
  (51865, 0x10010000),
  (51875, 0x10010000),
  (51885, 0x10010000),
  (51895, 0x10010000),
  (51905, 0x10010000),
  (51915, 0x10010000),
  (51925, 0x10010000),
  (51935, 0x10010000),
  (51945, 0x10010000),
  (51955, 0x10010000),
  (51965, 0x10010000),
  (51975, 0x10010000),
  (51985, 0x10010000),
  (51995, 0x10010000),
  (52005, 0x10010000),
  (52015, 0x10010000),
  (52025, 0x10010000),
  (52035, 0x10010000),
  (52045, 0x10010000),
  (52055, 0x10010000),
  (52065, 0x10010000),
  (52075, 0x10010000),
  (52085, 0x10010000),
  (52095, 0x10010000),
  (52105, 0x10010000),
  (52115, 0x10010000),
  (52125, 0x10010000),
  (52135, 0x10010000),
  (52145, 0x10010000),
  (52155, 0x10010000),
  (52165, 0x10010000)] = true := by
  decide +kernel

private theorem c6_236 : run g6 6 cl6 52175 [(52175, 0x10010000),
  (52185, 0x10010000),
  (52195, 0x10010000),
  (52205, 0x10010000),
  (52215, 0x10010000),
  (52225, 0x10010000),
  (52235, 0x10010000),
  (52245, 0x10010000),
  (52255, 0x10010000),
  (52265, 0x10010000),
  (52275, 0x10010000),
  (52285, 0x10010000),
  (52295, 0x10010000),
  (52305, 0x10010000),
  (52315, 0x10010000),
  (52325, 0x10010000),
  (52335, 0x10010000),
  (52345, 0x10010000),
  (52355, 0x10010000),
  (52365, 0x10010000),
  (52375, 0x10010000),
  (52385, 0x10010000),
  (52395, 0x10010000),
  (52405, 0x10010000),
  (52415, 0x10010000),
  (52425, 0x10010000),
  (52435, 0x10010000),
  (52445, 0x10010000),
  (52455, 0x10010000),
  (52465, 0x10010000),
  (52475, 0x10010000),
  (52485, 0x10010000),
  (52495, 0x10010000),
  (52505, 0x10010000),
  (52515, 0x10010000),
  (52525, 0x10010000),
  (52535, 0x10010000),
  (52545, 0x10010000),
  (52555, 0x10010000),
  (52565, 0x10010000),
  (52575, 0x10010000),
  (52585, 0x10010000),
  (52595, 0x10010000),
  (52605, 0x10010000),
  (52615, 0x10010000),
  (52625, 0x10010000),
  (52635, 0x10010000),
  (52645, 0x10010000),
  (52655, 0x10010000),
  (52665, 0x10010000),
  (52675, 0x10010000),
  (52685, 0x10010000),
  (52695, 0x10010000),
  (52705, 0x10010000),
  (52715, 0x10010000),
  (52725, 0x10010000),
  (52735, 0x10010000),
  (52745, 0x10010000),
  (52755, 0x10010000),
  (52765, 0x10010000),
  (52775, 0x10010000),
  (52785, 0x10010000),
  (52795, 0x10010000),
  (52805, 0x10010000)] = true := by
  decide +kernel

private theorem c6_237 : run g6 6 cl6 52815 [(52815, 0x10010000),
  (52825, 0x10010000),
  (52835, 0x10010000),
  (52845, 0x10010000),
  (52855, 0x10010000),
  (52865, 0x10010000),
  (52875, 0x10010000),
  (52885, 0x10010000),
  (52895, 0x10010000),
  (52905, 0x10010000),
  (52915, 0x10010000),
  (52925, 0x10010000),
  (52935, 0x10010000),
  (52945, 0x10010000),
  (52955, 0x10010000),
  (52965, 0x10000000),
  (52975, 0x10000000),
  (52985, 0x10000000),
  (52995, 0x10000000),
  (53005, 0x10000000),
  (53015, 0x10000000),
  (53025, 0x10000000),
  (53035, 0x10000000),
  (53045, 0x10000000),
  (53055, 0x10000000),
  (53065, 0x10000000),
  (53075, 0x10000000),
  (53085, 0x10000000),
  (53095, 0x10000000),
  (53105, 0x10000000),
  (53115, 0x10000000),
  (53125, 0x10000000),
  (53135, 0x10000000),
  (53145, 0x10000000),
  (53155, 0x10000000),
  (53165, 0x10000000),
  (53175, 0x10000000),
  (53185, 0x10000000),
  (53195, 0x10000000),
  (53205, 0x10000000),
  (53215, 0x10000000),
  (53225, 0x10000000),
  (53235, 0x10000000),
  (53245, 0x10000000),
  (53255, 0x10000000),
  (53265, 0x10000000),
  (53275, 0x10000000),
  (53285, 0x10000000),
  (53295, 0x10000000),
  (53305, 0x10000000),
  (53315, 0x10000000),
  (53325, 0x10000000),
  (53335, 0x10000000),
  (53345, 0x10000000),
  (53355, 0x10000000),
  (53365, 0x10000000),
  (53375, 0x10000000),
  (53385, 0x10000000),
  (53395, 0x10000000),
  (53405, 0x10000000),
  (53415, 0x10000000),
  (53425, 0x10000000),
  (53435, 0x10000000),
  (53445, 0x10000000)] = true := by
  decide +kernel

private theorem c6_238 : run g6 6 cl6 53455 [(53455, 0x10000000),
  (53465, 0x10000000),
  (53475, 0x10000000),
  (53485, 0x10000000),
  (53495, 0x10000000),
  (53505, 0x10000000),
  (53515, 0x10000000),
  (53525, 0x10000000),
  (53535, 0x10000000),
  (53545, 0x10000000),
  (53555, 0x10000000),
  (53565, 0x10000000),
  (53575, 0x10000000),
  (53585, 0x10000000),
  (53595, 0x10000000),
  (53605, 0x10000000),
  (53615, 0x10000000),
  (53625, 0x10000000),
  (53635, 0x10000000),
  (53645, 0x10000000),
  (53655, 0x10000000),
  (53665, 0x10000000),
  (53675, 0x10000000),
  (53685, 0x10000000),
  (53695, 0x10000000),
  (53705, 0x10000000),
  (53715, 0x10000000),
  (53725, 0x10000000),
  (53735, 0x10000000),
  (53745, 0x10000000),
  (53755, 0x10000000),
  (53765, 0x10000000),
  (53775, 0x10000000),
  (53785, 0x10000000),
  (53795, 0x10000000),
  (53805, 0x10000000),
  (53815, 0x10000000),
  (53825, 0x10000000),
  (53835, 0x10000000),
  (53845, 0x10000000),
  (53855, 0x10000000),
  (53865, 0x10000000),
  (53875, 0x10000000),
  (53885, 0x10000000),
  (53895, 0x10000000),
  (53905, 0x10000000),
  (53915, 0x10000000),
  (53925, 0x10000000),
  (53935, 0x10000000),
  (53945, 0x10000000),
  (53955, 0x10000000),
  (53965, 0x10000000),
  (53975, 0x10000000),
  (53985, 0x10000000),
  (53995, 0x10000000),
  (54005, 0x10000000),
  (54015, 0x10000000),
  (54025, 0x10000000),
  (54035, 0x10000000),
  (54045, 0x10000000),
  (54055, 0x10000000),
  (54065, 0x10000000),
  (54075, 0x10000000),
  (54085, 0x10000000)] = true := by
  decide +kernel

private theorem c6_239 : run g6 6 cl6 54095 [(54095, 0x10000000),
  (54105, 0x10000000),
  (54115, 0x10000000),
  (54125, 0x10000000),
  (54135, 0x10000000),
  (54145, 0x10000000),
  (54155, 0x10000000),
  (54165, 0x10000000),
  (54175, 0x10000000),
  (54185, 0x10000000),
  (54195, 0x10000000),
  (54205, 0x10000000),
  (54215, 0x10000000),
  (54225, 0x10000000),
  (54235, 0x10000000),
  (54245, 0x10000000),
  (54255, 0x10000000),
  (54265, 0x10000000),
  (54275, 0x10000000),
  (54285, 0x10000000),
  (54295, 0x10000000),
  (54305, 0x10000000),
  (54315, 0x10000000),
  (54325, 0x10000000),
  (54335, 0x10000000),
  (54345, 0x10000000),
  (54355, 0x10000000),
  (54365, 0x10000000),
  (54375, 0x10000000),
  (54385, 0x10000000),
  (54395, 0x10000000),
  (54405, 0x10000000),
  (54415, 0x10000000),
  (54425, 0x10000000),
  (54435, 0x10000000),
  (54445, 0x10000000),
  (54455, 0x10000000),
  (54465, 0x10000000),
  (54475, 0x10000000),
  (54485, 0x10000000),
  (54495, 0x10000000),
  (54505, 0x10000000),
  (54515, 0x10000000),
  (54525, 0x10000000),
  (54535, 0x10000000),
  (54545, 0x10000000),
  (54555, 0x10000000),
  (54565, 0x10000000),
  (54575, 0x10000000),
  (54585, 0x10000000),
  (54595, 0x10000000),
  (54605, 0x10000000),
  (54615, 0x10000000),
  (54625, 0x10000000),
  (54635, 0x10000000),
  (54645, 0x10000000),
  (54655, 0x10000000),
  (54665, 0x10000000),
  (54675, 0x10000000),
  (54685, 0x10000000),
  (54695, 0x10000000),
  (54705, 0x10000000),
  (54715, 0x10000000),
  (54725, 0x10000000)] = true := by
  decide +kernel

private theorem c6_240 : run g6 6 cl6 54735 [(54735, 0x10000000),
  (54745, 0x10000000),
  (54755, 0x10000000),
  (54765, 0x10000000),
  (54775, 0x10000000),
  (54785, 0x10000000),
  (54795, 0x10000000),
  (54805, 0x10000000),
  (54815, 0x10000000),
  (54825, 0x10000000),
  (54835, 0x10000000),
  (54845, 0x10000000),
  (54855, 0x10000000),
  (54865, 0x10000000),
  (54875, 0x10000000),
  (54885, 0x10000000),
  (54895, 0x10000000),
  (54905, 0x10000000),
  (54915, 0x10000000),
  (54925, 0x10000000),
  (54935, 0x100000000000),
  (54945, 0x100000000000),
  (54955, 0x100000000000),
  (54965, 0x100000000000),
  (54975, 0x100000000000),
  (54985, 0x100000000000),
  (54995, 0x100000000000),
  (55005, 0x100000000000),
  (55015, 0x100000000000),
  (55025, 0x100000000000),
  (55035, 0x100000000000),
  (55045, 0x100000000000),
  (55055, 0x100000000000),
  (55065, 0x100000000000),
  (55075, 0x100000000000),
  (55085, 0x100000000000),
  (55095, 0x100000000000),
  (55105, 0x100000000000),
  (55115, 0x100000000000),
  (55125, 0x100000000000),
  (55135, 0x100000000000),
  (55145, 0x100000000000),
  (55155, 0x100000000000),
  (55165, 0x100000000000),
  (55175, 0x100000000000),
  (55185, 0x100000000000),
  (55195, 0x100000000000),
  (55205, 0x100000000000),
  (55215, 0x100000000000),
  (55225, 0x100000000000),
  (55235, 0x100000000000),
  (55245, 0x100000000000),
  (55255, 0x100000000000),
  (55265, 0x100000000000),
  (55275, 0x100000000000),
  (55285, 0x100000000000),
  (55295, 0x100000000000),
  (55305, 0x100000000000),
  (55315, 0x100000000000),
  (55325, 0x100000000000),
  (55335, 0x100000000000),
  (55345, 0x100000000000),
  (55355, 0x100000000000),
  (55365, 0x100000000000)] = true := by
  decide +kernel

private theorem c6_241 : run g6 6 cl6 55375 [(55375, 0x100000000000),
  (55385, 0x100000000000),
  (55395, 0x100000000000),
  (55405, 0x100000000000),
  (55415, 0x100000000000),
  (55425, 0x100000000000),
  (55435, 0x100000000000),
  (55445, 0x100000000000),
  (55455, 0x100000000000),
  (55465, 0x100000000000),
  (55475, 0x100000000000),
  (55485, 0x100000000000),
  (55495, 0x100000000000),
  (55505, 0x100000000000),
  (55515, 0x100000000000),
  (55525, 0x100000000000),
  (55535, 0x100000000000),
  (55545, 0x100000000000),
  (55555, 0x100000000000),
  (55565, 0x100000000000),
  (55575, 0x100000000000),
  (55585, 0x100000000000),
  (55595, 0x100000000000),
  (55605, 0x100000000000),
  (55615, 0x100000000000),
  (55625, 0x100000000000),
  (55635, 0x100000000000),
  (55645, 0x100000000000),
  (55655, 0x100000000000),
  (55665, 0x100000000000),
  (55675, 0x100000000000),
  (55685, 0x100000000000),
  (55695, 0x100000000000),
  (55705, 0x100000000000),
  (55715, 0x100000000000),
  (55725, 0x100000000000),
  (55735, 0x100000000000),
  (55745, 0x100000000000),
  (55755, 0x100000000000),
  (55765, 0x100000000000),
  (55775, 0x100000000000),
  (55785, 0x100000000000),
  (55795, 0x100000000000),
  (55805, 0x100000000000),
  (55815, 0x100000000000),
  (55825, 0x100000000000),
  (55835, 0x100000000000),
  (55845, 0x100000000000),
  (55855, 0x100000000000),
  (55865, 0x100000000000),
  (55875, 0x100000000000),
  (55885, 0x100000000000),
  (55895, 0x100000000000),
  (55905, 0x100000000000),
  (55915, 0x100000000000),
  (55925, 0x100000000000),
  (55935, 0x100000000000),
  (55945, 0x100000000000),
  (55955, 0x100000000000),
  (55965, 0x100000000000),
  (55975, 0x100000000000),
  (55985, 0x100000000000),
  (55995, 0x100000000000),
  (56005, 0x100000000000)] = true := by
  decide +kernel

private theorem c6_242 : run g6 6 cl6 56015 [(56015, 0x100000000000),
  (56025, 0x100000000000),
  (56035, 0x100000000000),
  (56045, 0x100000000000),
  (56055, 0x100000000000),
  (56065, 0x100000000000),
  (56075, 0x100000000000),
  (56085, 0x100000000000),
  (56095, 0x100000000000),
  (56105, 0x100000000000),
  (56115, 0x100000000000),
  (56125, 0x100000000000),
  (56135, 0x100000000000),
  (56145, 0x100000000000),
  (56155, 0x100000000000),
  (56165, 0x100000000000),
  (56175, 0x100000000000),
  (56185, 0x100000000000),
  (56195, 0x100000000000),
  (56205, 0x100000000000),
  (56215, 0x100000000000),
  (56225, 0x100000000000),
  (56235, 0x100000000000),
  (56245, 0x100000000000),
  (56255, 0x100000000000),
  (56265, 0x100000000000),
  (56275, 0x100000000000),
  (56285, 0x100000000000),
  (56295, 0x100000000000),
  (56305, 0x100000000000),
  (56315, 0x100000000000),
  (56325, 0x100000000000),
  (56335, 0x100000000000),
  (56345, 0x100000000000),
  (56355, 0x100000000000),
  (56365, 0x100000000000),
  (56375, 0x100000000000),
  (56385, 0x100000000000),
  (56395, 0x100000000000),
  (56405, 0x100000000000),
  (56415, 0x100000000000),
  (56425, 0x100000000000),
  (56435, 0x100000000000),
  (56445, 0x100000000000),
  (56455, 0x100000000000),
  (56465, 0x100000000000),
  (56475, 0x100000000000),
  (56485, 0x100000000000),
  (56495, 0x100000000000),
  (56505, 0x100000000000),
  (56515, 0x100000000000),
  (56525, 0x100000000000),
  (56535, 0x100000000000),
  (56545, 0x100000000000),
  (56555, 0x100000000000),
  (56565, 0x100000000000),
  (56575, 0x100000000000),
  (56585, 0x100000000000),
  (56595, 0x100000000000),
  (56605, 0x100000000000),
  (56615, 0x100000000000),
  (56625, 0x100000000000),
  (56635, 0x100000000000),
  (56645, 0x100000000000)] = true := by
  decide +kernel

private theorem c6_243 : run g6 6 cl6 56655 [(56655, 0x0),
  (56665, 0x0),
  (56675, 0x0),
  (56685, 0x0),
  (56695, 0x0),
  (56705, 0x0),
  (56715, 0x0),
  (56725, 0x0),
  (56735, 0x0),
  (56745, 0x0),
  (56755, 0x0),
  (56765, 0x0),
  (56775, 0x0),
  (56785, 0x0),
  (56795, 0x0),
  (56805, 0x0),
  (56815, 0x0),
  (56825, 0x0),
  (56835, 0x0),
  (56845, 0x0),
  (56855, 0x0),
  (56865, 0x0),
  (56875, 0x0),
  (56885, 0x0),
  (56895, 0x0),
  (56905, 0x0),
  (56915, 0x0),
  (56925, 0x0),
  (56935, 0x0),
  (56945, 0x0),
  (56955, 0x0),
  (56965, 0x0),
  (56975, 0x0),
  (56985, 0x0),
  (56995, 0x0),
  (57005, 0x0),
  (57015, 0x0),
  (57025, 0x0),
  (57035, 0x0),
  (57045, 0x0),
  (57055, 0x0),
  (57065, 0x0),
  (57075, 0x0),
  (57085, 0x0),
  (57095, 0x0),
  (57105, 0x0),
  (57115, 0x0),
  (57125, 0x0),
  (57135, 0x0),
  (57145, 0x0),
  (57155, 0x0),
  (57165, 0x0),
  (57175, 0x0),
  (57185, 0x0),
  (57195, 0x0),
  (57205, 0x0),
  (57215, 0x0),
  (57225, 0x0),
  (57235, 0x0),
  (57245, 0x0),
  (57255, 0x0),
  (57265, 0x0),
  (57275, 0x0),
  (57285, 0x0)] = true := by
  decide +kernel

private theorem c6_244 : run g6 6 cl6 57295 [(57295, 0x0),
  (57305, 0x0),
  (57315, 0x0),
  (57325, 0x0),
  (57335, 0x0),
  (57345, 0x0),
  (57355, 0x0),
  (57365, 0x0),
  (57375, 0x0),
  (57385, 0x0),
  (57395, 0x0),
  (57405, 0x0),
  (57415, 0x0),
  (57425, 0x0),
  (57435, 0x0),
  (57445, 0x0),
  (57455, 0x0),
  (57465, 0x0),
  (57475, 0x0),
  (57485, 0x0),
  (57495, 0x0),
  (57505, 0x0),
  (57515, 0x0),
  (57525, 0x0),
  (57535, 0x0),
  (57545, 0x0),
  (57555, 0x0),
  (57565, 0x0),
  (57575, 0x0),
  (57585, 0x0),
  (57595, 0x0),
  (57605, 0x0),
  (57615, 0x0),
  (57625, 0x0),
  (57635, 0x0),
  (57645, 0x0),
  (57655, 0x0),
  (57665, 0x0),
  (57675, 0x0),
  (57685, 0x0),
  (57695, 0x0),
  (57705, 0x0),
  (57715, 0x0),
  (57725, 0x0),
  (57735, 0x0),
  (57745, 0x0),
  (57755, 0x0),
  (57765, 0x0),
  (57775, 0x0),
  (57785, 0x0),
  (57795, 0x0),
  (57805, 0x0),
  (57815, 0x0),
  (57825, 0x0),
  (57835, 0x0),
  (57845, 0x0),
  (57855, 0x0),
  (57865, 0x0),
  (57875, 0x0),
  (57885, 0x0),
  (57895, 0x0),
  (57905, 0x0),
  (57915, 0x0),
  (57925, 0x0)] = true := by
  decide +kernel

private theorem c6_245 : run g6 6 cl6 57935 [(57935, 0x0),
  (57945, 0x0),
  (57955, 0x0),
  (57965, 0x0),
  (57975, 0x0),
  (57985, 0x0),
  (57995, 0x0),
  (58005, 0x0),
  (58015, 0x0),
  (58025, 0x0),
  (58035, 0x0),
  (58045, 0x0),
  (58055, 0x0),
  (58065, 0x0),
  (58075, 0x0),
  (58085, 0x0),
  (58095, 0x0),
  (58105, 0x0),
  (58115, 0x0),
  (58125, 0x0),
  (58135, 0x0),
  (58145, 0x0),
  (58155, 0x0),
  (58165, 0x0),
  (58175, 0x0),
  (58185, 0x0),
  (58195, 0x0),
  (58205, 0x0),
  (58215, 0x0),
  (58225, 0x0),
  (58235, 0x0),
  (58245, 0x0),
  (58255, 0x0),
  (58265, 0x0),
  (58275, 0x0),
  (58285, 0x0),
  (58295, 0x0),
  (58305, 0x0),
  (58315, 0x0),
  (58325, 0x0),
  (58335, 0x0),
  (58345, 0x0),
  (58355, 0x0),
  (58365, 0x0),
  (58375, 0x0),
  (58385, 0x0),
  (58395, 0x0),
  (58405, 0x0),
  (58415, 0x0),
  (58425, 0x0),
  (58435, 0x0),
  (58445, 0x0),
  (58455, 0x0),
  (58465, 0x0),
  (58475, 0x0),
  (58485, 0x0),
  (58495, 0x0),
  (58505, 0x0),
  (58515, 0x0),
  (58525, 0x0),
  (58535, 0x0),
  (58545, 0x0),
  (58555, 0x0),
  (58565, 0x0)] = true := by
  decide +kernel

private theorem c6_246 : run g6 6 cl6 58575 [(58575, 0x0),
  (58585, 0x0),
  (58595, 0x0),
  (58605, 0x0),
  (58615, 0x0),
  (58625, 0x0),
  (58635, 0x0),
  (58645, 0x0),
  (58655, 0x0),
  (58665, 0x0),
  (58675, 0x0),
  (58685, 0x0),
  (58695, 0x0),
  (58705, 0x0),
  (58715, 0x0),
  (58725, 0x0),
  (58735, 0x0),
  (58745, 0x0),
  (58755, 0x0),
  (58765, 0x0),
  (58775, 0x0),
  (58785, 0x0),
  (58795, 0x0),
  (58805, 0x0),
  (58815, 0x0),
  (58825, 0x0),
  (58835, 0x0),
  (58845, 0x0),
  (58855, 0x0),
  (58865, 0x0),
  (58875, 0x0),
  (58885, 0x0),
  (58895, 0x0),
  (58905, 0x0),
  (58915, 0x0),
  (58925, 0x0),
  (58935, 0x0),
  (58945, 0x0),
  (58955, 0x0),
  (58965, 0x0),
  (58975, 0x0),
  (58985, 0x0),
  (58995, 0x0),
  (59005, 0x0),
  (59015, 0x0),
  (59025, 0x0),
  (59035, 0x0),
  (59045, 0x0),
  (59055, 0x0),
  (59065, 0x0),
  (59075, 0x0),
  (59085, 0x0),
  (59095, 0x0),
  (59105, 0x0),
  (59115, 0x0),
  (59125, 0x0),
  (59135, 0x0),
  (59145, 0x0),
  (59155, 0x0),
  (59165, 0x0),
  (59175, 0x0),
  (59185, 0x0),
  (59195, 0x0),
  (59205, 0x0)] = true := by
  decide +kernel

private theorem c6_247 : run g6 6 cl6 59215 [(59215, 0x0),
  (59225, 0x0),
  (59235, 0x0),
  (59245, 0x0),
  (59255, 0x0),
  (59265, 0x0),
  (59275, 0x0),
  (59285, 0x0),
  (59295, 0x0),
  (59305, 0x0),
  (59315, 0x0),
  (59325, 0x0),
  (59335, 0x0),
  (59345, 0x0),
  (59355, 0x0),
  (59365, 0x0),
  (59375, 0x0),
  (59385, 0x0),
  (59395, 0x0),
  (59405, 0x0),
  (59415, 0x0),
  (59425, 0x0),
  (59435, 0x0),
  (59445, 0x0),
  (59455, 0x0),
  (59465, 0x0),
  (59475, 0x0),
  (59485, 0x0),
  (59495, 0x0),
  (59505, 0x0),
  (59515, 0x0),
  (59525, 0x0),
  (59535, 0x0),
  (59545, 0x0),
  (59555, 0x0),
  (59565, 0x0),
  (59575, 0x0),
  (59585, 0x0),
  (59595, 0x0),
  (59605, 0x0),
  (59615, 0x0),
  (59625, 0x0),
  (59635, 0x0),
  (59645, 0x0),
  (59655, 0x0),
  (59665, 0x0),
  (59675, 0x0),
  (59685, 0x0),
  (59695, 0x0),
  (59705, 0x0),
  (59715, 0x0),
  (59725, 0x0),
  (59735, 0x0),
  (59745, 0x0),
  (59755, 0x0),
  (59765, 0x0),
  (59775, 0x0),
  (59785, 0x0),
  (59795, 0x0),
  (59805, 0x0),
  (59815, 0x0),
  (59825, 0x0),
  (59835, 0x0),
  (59845, 0x0)] = true := by
  decide +kernel

private theorem c6_248 : run g6 6 cl6 59855 [(59855, 0x0),
  (59865, 0x0),
  (59875, 0x0),
  (59885, 0x0),
  (59895, 0x0),
  (59905, 0x0),
  (59915, 0x0),
  (59925, 0x0),
  (59935, 0x0),
  (59945, 0x0),
  (59955, 0x0),
  (59965, 0x0),
  (59975, 0x0),
  (59985, 0x0),
  (59995, 0x0),
  (60005, 0x0),
  (60015, 0x0),
  (60025, 0x0),
  (60035, 0x0),
  (60045, 0x0),
  (60055, 0x0),
  (60065, 0x0),
  (60075, 0x0),
  (60085, 0x0),
  (60095, 0x0),
  (60105, 0x0),
  (60115, 0x0),
  (60125, 0x0),
  (60135, 0x0),
  (60145, 0x0),
  (60155, 0x0),
  (60165, 0x0),
  (60175, 0x0),
  (60185, 0x0),
  (60195, 0x0),
  (60205, 0x0),
  (60215, 0x0),
  (60225, 0x0),
  (60235, 0x0),
  (60245, 0x0),
  (60255, 0x0),
  (60265, 0x0),
  (60275, 0x0),
  (60285, 0x0),
  (60295, 0x0),
  (60305, 0x0),
  (60315, 0x0),
  (60325, 0x0),
  (60335, 0x0),
  (60345, 0x0),
  (60355, 0x0),
  (60365, 0x0),
  (60375, 0x0),
  (60385, 0x0),
  (60395, 0x0),
  (60405, 0x0),
  (60415, 0x0),
  (60425, 0x0),
  (60435, 0x0),
  (60445, 0x0),
  (60455, 0x0),
  (60465, 0x0),
  (60475, 0x0),
  (60485, 0x0)] = true := by
  decide +kernel

private theorem c6_249 : run g6 6 cl6 60495 [(60495, 0x0),
  (60505, 0x0),
  (60515, 0x0),
  (60525, 0x0),
  (60535, 0x0),
  (60545, 0x0),
  (60555, 0x0),
  (60565, 0x0),
  (60575, 0x0),
  (60585, 0x0),
  (60595, 0x0),
  (60605, 0x0),
  (60615, 0x0),
  (60625, 0x0),
  (60635, 0x0),
  (60645, 0x0),
  (60655, 0x0),
  (60665, 0x0),
  (60675, 0x0),
  (60685, 0x0),
  (60695, 0x0),
  (60705, 0x0),
  (60715, 0x0),
  (60725, 0x0),
  (60735, 0x0),
  (60745, 0x0),
  (60755, 0x0),
  (60765, 0x0),
  (60775, 0x0),
  (60785, 0x0),
  (60795, 0x0),
  (60805, 0x0),
  (60815, 0x0),
  (60825, 0x0),
  (60835, 0x0)] = true := by
  decide +kernel

private theorem q6_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 645) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 345 with hx0_12 | hx0_12
  · rcases Nat.lt_or_ge d 195 with hx0_6 | hx0_6
    · rcases Nat.lt_or_ge d 95 with hx0_3 | hx0_3
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
        exact run_sound _ 5 k c6_0 hk
      · rcases Nat.lt_or_ge d 145 with hx1_3 | hx1_3
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 95 + 10 * k := ⟨(d - 95) / 10, by omega, by omega⟩
          exact run_sound _ 95 k c6_1 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 145 + 10 * k := ⟨(d - 145) / 10, by omega, by omega⟩
          exact run_sound _ 145 k c6_2 hk
    · rcases Nat.lt_or_ge d 245 with hx3_6 | hx3_6
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 195 + 10 * k := ⟨(d - 195) / 10, by omega, by omega⟩
        exact run_sound _ 195 k c6_3 hk
      · rcases Nat.lt_or_ge d 295 with hx4_6 | hx4_6
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 245 + 10 * k := ⟨(d - 245) / 10, by omega, by omega⟩
          exact run_sound _ 245 k c6_4 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 295 + 10 * k := ⟨(d - 295) / 10, by omega, by omega⟩
          exact run_sound _ 295 k c6_5 hk
  · rcases Nat.lt_or_ge d 495 with hx6_12 | hx6_12
    · rcases Nat.lt_or_ge d 395 with hx6_9 | hx6_9
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 345 + 10 * k := ⟨(d - 345) / 10, by omega, by omega⟩
        exact run_sound _ 345 k c6_6 hk
      · rcases Nat.lt_or_ge d 445 with hx7_9 | hx7_9
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 395 + 10 * k := ⟨(d - 395) / 10, by omega, by omega⟩
          exact run_sound _ 395 k c6_7 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 445 + 10 * k := ⟨(d - 445) / 10, by omega, by omega⟩
          exact run_sound _ 445 k c6_8 hk
    · rcases Nat.lt_or_ge d 545 with hx9_12 | hx9_12
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 495 + 10 * k := ⟨(d - 495) / 10, by omega, by omega⟩
        exact run_sound _ 495 k c6_9 hk
      · rcases Nat.lt_or_ge d 595 with hx10_12 | hx10_12
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 545 + 10 * k := ⟨(d - 545) / 10, by omega, by omega⟩
          exact run_sound _ 545 k c6_10 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 595 + 10 * k := ⟨(d - 595) / 10, by omega, by omega⟩
          exact run_sound _ 595 k c6_11 hk

private theorem q6_1 {d : ℕ} (hd10 : d % 10 = 5) (hl : 645 ≤ d) (hd : d < 1245) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 945 with hx12_24 | hx12_24
  · rcases Nat.lt_or_ge d 795 with hx12_18 | hx12_18
    · rcases Nat.lt_or_ge d 695 with hx12_15 | hx12_15
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 645 + 10 * k := ⟨(d - 645) / 10, by omega, by omega⟩
        exact run_sound _ 645 k c6_12 hk
      · rcases Nat.lt_or_ge d 745 with hx13_15 | hx13_15
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 695 + 10 * k := ⟨(d - 695) / 10, by omega, by omega⟩
          exact run_sound _ 695 k c6_13 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 745 + 10 * k := ⟨(d - 745) / 10, by omega, by omega⟩
          exact run_sound _ 745 k c6_14 hk
    · rcases Nat.lt_or_ge d 845 with hx15_18 | hx15_18
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 795 + 10 * k := ⟨(d - 795) / 10, by omega, by omega⟩
        exact run_sound _ 795 k c6_15 hk
      · rcases Nat.lt_or_ge d 895 with hx16_18 | hx16_18
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 845 + 10 * k := ⟨(d - 845) / 10, by omega, by omega⟩
          exact run_sound _ 845 k c6_16 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 895 + 10 * k := ⟨(d - 895) / 10, by omega, by omega⟩
          exact run_sound _ 895 k c6_17 hk
  · rcases Nat.lt_or_ge d 1095 with hx18_24 | hx18_24
    · rcases Nat.lt_or_ge d 995 with hx18_21 | hx18_21
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 945 + 10 * k := ⟨(d - 945) / 10, by omega, by omega⟩
        exact run_sound _ 945 k c6_18 hk
      · rcases Nat.lt_or_ge d 1045 with hx19_21 | hx19_21
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 995 + 10 * k := ⟨(d - 995) / 10, by omega, by omega⟩
          exact run_sound _ 995 k c6_19 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1045 + 10 * k := ⟨(d - 1045) / 10, by omega, by omega⟩
          exact run_sound _ 1045 k c6_20 hk
    · rcases Nat.lt_or_ge d 1145 with hx21_24 | hx21_24
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1095 + 10 * k := ⟨(d - 1095) / 10, by omega, by omega⟩
        exact run_sound _ 1095 k c6_21 hk
      · rcases Nat.lt_or_ge d 1195 with hx22_24 | hx22_24
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1145 + 10 * k := ⟨(d - 1145) / 10, by omega, by omega⟩
          exact run_sound _ 1145 k c6_22 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1195 + 10 * k := ⟨(d - 1195) / 10, by omega, by omega⟩
          exact run_sound _ 1195 k c6_23 hk

private theorem q6_2 {d : ℕ} (hd10 : d % 10 = 5) (hl : 1245 ≤ d) (hd : d < 1845) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 1545 with hx24_36 | hx24_36
  · rcases Nat.lt_or_ge d 1395 with hx24_30 | hx24_30
    · rcases Nat.lt_or_ge d 1295 with hx24_27 | hx24_27
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1245 + 10 * k := ⟨(d - 1245) / 10, by omega, by omega⟩
        exact run_sound _ 1245 k c6_24 hk
      · rcases Nat.lt_or_ge d 1345 with hx25_27 | hx25_27
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1295 + 10 * k := ⟨(d - 1295) / 10, by omega, by omega⟩
          exact run_sound _ 1295 k c6_25 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1345 + 10 * k := ⟨(d - 1345) / 10, by omega, by omega⟩
          exact run_sound _ 1345 k c6_26 hk
    · rcases Nat.lt_or_ge d 1445 with hx27_30 | hx27_30
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1395 + 10 * k := ⟨(d - 1395) / 10, by omega, by omega⟩
        exact run_sound _ 1395 k c6_27 hk
      · rcases Nat.lt_or_ge d 1495 with hx28_30 | hx28_30
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1445 + 10 * k := ⟨(d - 1445) / 10, by omega, by omega⟩
          exact run_sound _ 1445 k c6_28 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1495 + 10 * k := ⟨(d - 1495) / 10, by omega, by omega⟩
          exact run_sound _ 1495 k c6_29 hk
  · rcases Nat.lt_or_ge d 1695 with hx30_36 | hx30_36
    · rcases Nat.lt_or_ge d 1595 with hx30_33 | hx30_33
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1545 + 10 * k := ⟨(d - 1545) / 10, by omega, by omega⟩
        exact run_sound _ 1545 k c6_30 hk
      · rcases Nat.lt_or_ge d 1645 with hx31_33 | hx31_33
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1595 + 10 * k := ⟨(d - 1595) / 10, by omega, by omega⟩
          exact run_sound _ 1595 k c6_31 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1645 + 10 * k := ⟨(d - 1645) / 10, by omega, by omega⟩
          exact run_sound _ 1645 k c6_32 hk
    · rcases Nat.lt_or_ge d 1745 with hx33_36 | hx33_36
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1695 + 10 * k := ⟨(d - 1695) / 10, by omega, by omega⟩
        exact run_sound _ 1695 k c6_33 hk
      · rcases Nat.lt_or_ge d 1795 with hx34_36 | hx34_36
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1745 + 10 * k := ⟨(d - 1745) / 10, by omega, by omega⟩
          exact run_sound _ 1745 k c6_34 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1795 + 10 * k := ⟨(d - 1795) / 10, by omega, by omega⟩
          exact run_sound _ 1795 k c6_35 hk

private theorem q6_3 {d : ℕ} (hd10 : d % 10 = 5) (hl : 1845 ≤ d) (hd : d < 2445) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 2145 with hx36_48 | hx36_48
  · rcases Nat.lt_or_ge d 1995 with hx36_42 | hx36_42
    · rcases Nat.lt_or_ge d 1895 with hx36_39 | hx36_39
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1845 + 10 * k := ⟨(d - 1845) / 10, by omega, by omega⟩
        exact run_sound _ 1845 k c6_36 hk
      · rcases Nat.lt_or_ge d 1945 with hx37_39 | hx37_39
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1895 + 10 * k := ⟨(d - 1895) / 10, by omega, by omega⟩
          exact run_sound _ 1895 k c6_37 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1945 + 10 * k := ⟨(d - 1945) / 10, by omega, by omega⟩
          exact run_sound _ 1945 k c6_38 hk
    · rcases Nat.lt_or_ge d 2045 with hx39_42 | hx39_42
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1995 + 10 * k := ⟨(d - 1995) / 10, by omega, by omega⟩
        exact run_sound _ 1995 k c6_39 hk
      · rcases Nat.lt_or_ge d 2095 with hx40_42 | hx40_42
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2045 + 10 * k := ⟨(d - 2045) / 10, by omega, by omega⟩
          exact run_sound _ 2045 k c6_40 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2095 + 10 * k := ⟨(d - 2095) / 10, by omega, by omega⟩
          exact run_sound _ 2095 k c6_41 hk
  · rcases Nat.lt_or_ge d 2295 with hx42_48 | hx42_48
    · rcases Nat.lt_or_ge d 2195 with hx42_45 | hx42_45
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2145 + 10 * k := ⟨(d - 2145) / 10, by omega, by omega⟩
        exact run_sound _ 2145 k c6_42 hk
      · rcases Nat.lt_or_ge d 2245 with hx43_45 | hx43_45
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2195 + 10 * k := ⟨(d - 2195) / 10, by omega, by omega⟩
          exact run_sound _ 2195 k c6_43 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2245 + 10 * k := ⟨(d - 2245) / 10, by omega, by omega⟩
          exact run_sound _ 2245 k c6_44 hk
    · rcases Nat.lt_or_ge d 2345 with hx45_48 | hx45_48
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2295 + 10 * k := ⟨(d - 2295) / 10, by omega, by omega⟩
        exact run_sound _ 2295 k c6_45 hk
      · rcases Nat.lt_or_ge d 2395 with hx46_48 | hx46_48
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2345 + 10 * k := ⟨(d - 2345) / 10, by omega, by omega⟩
          exact run_sound _ 2345 k c6_46 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2395 + 10 * k := ⟨(d - 2395) / 10, by omega, by omega⟩
          exact run_sound _ 2395 k c6_47 hk

private theorem q6_4 {d : ℕ} (hd10 : d % 10 = 5) (hl : 2445 ≤ d) (hd : d < 3045) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 2745 with hx48_60 | hx48_60
  · rcases Nat.lt_or_ge d 2595 with hx48_54 | hx48_54
    · rcases Nat.lt_or_ge d 2495 with hx48_51 | hx48_51
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2445 + 10 * k := ⟨(d - 2445) / 10, by omega, by omega⟩
        exact run_sound _ 2445 k c6_48 hk
      · rcases Nat.lt_or_ge d 2545 with hx49_51 | hx49_51
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2495 + 10 * k := ⟨(d - 2495) / 10, by omega, by omega⟩
          exact run_sound _ 2495 k c6_49 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2545 + 10 * k := ⟨(d - 2545) / 10, by omega, by omega⟩
          exact run_sound _ 2545 k c6_50 hk
    · rcases Nat.lt_or_ge d 2645 with hx51_54 | hx51_54
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2595 + 10 * k := ⟨(d - 2595) / 10, by omega, by omega⟩
        exact run_sound _ 2595 k c6_51 hk
      · rcases Nat.lt_or_ge d 2695 with hx52_54 | hx52_54
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2645 + 10 * k := ⟨(d - 2645) / 10, by omega, by omega⟩
          exact run_sound _ 2645 k c6_52 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2695 + 10 * k := ⟨(d - 2695) / 10, by omega, by omega⟩
          exact run_sound _ 2695 k c6_53 hk
  · rcases Nat.lt_or_ge d 2895 with hx54_60 | hx54_60
    · rcases Nat.lt_or_ge d 2795 with hx54_57 | hx54_57
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2745 + 10 * k := ⟨(d - 2745) / 10, by omega, by omega⟩
        exact run_sound _ 2745 k c6_54 hk
      · rcases Nat.lt_or_ge d 2845 with hx55_57 | hx55_57
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2795 + 10 * k := ⟨(d - 2795) / 10, by omega, by omega⟩
          exact run_sound _ 2795 k c6_55 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2845 + 10 * k := ⟨(d - 2845) / 10, by omega, by omega⟩
          exact run_sound _ 2845 k c6_56 hk
    · rcases Nat.lt_or_ge d 2945 with hx57_60 | hx57_60
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2895 + 10 * k := ⟨(d - 2895) / 10, by omega, by omega⟩
        exact run_sound _ 2895 k c6_57 hk
      · rcases Nat.lt_or_ge d 2995 with hx58_60 | hx58_60
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2945 + 10 * k := ⟨(d - 2945) / 10, by omega, by omega⟩
          exact run_sound _ 2945 k c6_58 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 2995 + 10 * k := ⟨(d - 2995) / 10, by omega, by omega⟩
          exact run_sound _ 2995 k c6_59 hk

private theorem q6_5 {d : ℕ} (hd10 : d % 10 = 5) (hl : 3045 ≤ d) (hd : d < 3645) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 3345 with hx60_72 | hx60_72
  · rcases Nat.lt_or_ge d 3195 with hx60_66 | hx60_66
    · rcases Nat.lt_or_ge d 3095 with hx60_63 | hx60_63
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3045 + 10 * k := ⟨(d - 3045) / 10, by omega, by omega⟩
        exact run_sound _ 3045 k c6_60 hk
      · rcases Nat.lt_or_ge d 3145 with hx61_63 | hx61_63
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3095 + 10 * k := ⟨(d - 3095) / 10, by omega, by omega⟩
          exact run_sound _ 3095 k c6_61 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3145 + 10 * k := ⟨(d - 3145) / 10, by omega, by omega⟩
          exact run_sound _ 3145 k c6_62 hk
    · rcases Nat.lt_or_ge d 3245 with hx63_66 | hx63_66
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3195 + 10 * k := ⟨(d - 3195) / 10, by omega, by omega⟩
        exact run_sound _ 3195 k c6_63 hk
      · rcases Nat.lt_or_ge d 3295 with hx64_66 | hx64_66
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3245 + 10 * k := ⟨(d - 3245) / 10, by omega, by omega⟩
          exact run_sound _ 3245 k c6_64 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3295 + 10 * k := ⟨(d - 3295) / 10, by omega, by omega⟩
          exact run_sound _ 3295 k c6_65 hk
  · rcases Nat.lt_or_ge d 3495 with hx66_72 | hx66_72
    · rcases Nat.lt_or_ge d 3395 with hx66_69 | hx66_69
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3345 + 10 * k := ⟨(d - 3345) / 10, by omega, by omega⟩
        exact run_sound _ 3345 k c6_66 hk
      · rcases Nat.lt_or_ge d 3445 with hx67_69 | hx67_69
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3395 + 10 * k := ⟨(d - 3395) / 10, by omega, by omega⟩
          exact run_sound _ 3395 k c6_67 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3445 + 10 * k := ⟨(d - 3445) / 10, by omega, by omega⟩
          exact run_sound _ 3445 k c6_68 hk
    · rcases Nat.lt_or_ge d 3545 with hx69_72 | hx69_72
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3495 + 10 * k := ⟨(d - 3495) / 10, by omega, by omega⟩
        exact run_sound _ 3495 k c6_69 hk
      · rcases Nat.lt_or_ge d 3595 with hx70_72 | hx70_72
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3545 + 10 * k := ⟨(d - 3545) / 10, by omega, by omega⟩
          exact run_sound _ 3545 k c6_70 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3595 + 10 * k := ⟨(d - 3595) / 10, by omega, by omega⟩
          exact run_sound _ 3595 k c6_71 hk

private theorem q6_6 {d : ℕ} (hd10 : d % 10 = 5) (hl : 3645 ≤ d) (hd : d < 4355) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 3995 with hx72_84 | hx72_84
  · rcases Nat.lt_or_ge d 3815 with hx72_78 | hx72_78
    · rcases Nat.lt_or_ge d 3695 with hx72_75 | hx72_75
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 3645 + 10 * k := ⟨(d - 3645) / 10, by omega, by omega⟩
        exact run_sound _ 3645 k c6_72 hk
      · rcases Nat.lt_or_ge d 3755 with hx73_75 | hx73_75
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 3695 + 10 * k := ⟨(d - 3695) / 10, by omega, by omega⟩
          exact run_sound _ 3695 k c6_73 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 3755 + 10 * k := ⟨(d - 3755) / 10, by omega, by omega⟩
          exact run_sound _ 3755 k c6_74 hk
    · rcases Nat.lt_or_ge d 3875 with hx75_78 | hx75_78
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 3815 + 10 * k := ⟨(d - 3815) / 10, by omega, by omega⟩
        exact run_sound _ 3815 k c6_75 hk
      · rcases Nat.lt_or_ge d 3935 with hx76_78 | hx76_78
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 3875 + 10 * k := ⟨(d - 3875) / 10, by omega, by omega⟩
          exact run_sound _ 3875 k c6_76 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 3935 + 10 * k := ⟨(d - 3935) / 10, by omega, by omega⟩
          exact run_sound _ 3935 k c6_77 hk
  · rcases Nat.lt_or_ge d 4175 with hx78_84 | hx78_84
    · rcases Nat.lt_or_ge d 4055 with hx78_81 | hx78_81
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 3995 + 10 * k := ⟨(d - 3995) / 10, by omega, by omega⟩
        exact run_sound _ 3995 k c6_78 hk
      · rcases Nat.lt_or_ge d 4115 with hx79_81 | hx79_81
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4055 + 10 * k := ⟨(d - 4055) / 10, by omega, by omega⟩
          exact run_sound _ 4055 k c6_79 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4115 + 10 * k := ⟨(d - 4115) / 10, by omega, by omega⟩
          exact run_sound _ 4115 k c6_80 hk
    · rcases Nat.lt_or_ge d 4235 with hx81_84 | hx81_84
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4175 + 10 * k := ⟨(d - 4175) / 10, by omega, by omega⟩
        exact run_sound _ 4175 k c6_81 hk
      · rcases Nat.lt_or_ge d 4295 with hx82_84 | hx82_84
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4235 + 10 * k := ⟨(d - 4235) / 10, by omega, by omega⟩
          exact run_sound _ 4235 k c6_82 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4295 + 10 * k := ⟨(d - 4295) / 10, by omega, by omega⟩
          exact run_sound _ 4295 k c6_83 hk

private theorem q6_7 {d : ℕ} (hd10 : d % 10 = 5) (hl : 4355 ≤ d) (hd : d < 5075) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 4715 with hx84_96 | hx84_96
  · rcases Nat.lt_or_ge d 4535 with hx84_90 | hx84_90
    · rcases Nat.lt_or_ge d 4415 with hx84_87 | hx84_87
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4355 + 10 * k := ⟨(d - 4355) / 10, by omega, by omega⟩
        exact run_sound _ 4355 k c6_84 hk
      · rcases Nat.lt_or_ge d 4475 with hx85_87 | hx85_87
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4415 + 10 * k := ⟨(d - 4415) / 10, by omega, by omega⟩
          exact run_sound _ 4415 k c6_85 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4475 + 10 * k := ⟨(d - 4475) / 10, by omega, by omega⟩
          exact run_sound _ 4475 k c6_86 hk
    · rcases Nat.lt_or_ge d 4595 with hx87_90 | hx87_90
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4535 + 10 * k := ⟨(d - 4535) / 10, by omega, by omega⟩
        exact run_sound _ 4535 k c6_87 hk
      · rcases Nat.lt_or_ge d 4655 with hx88_90 | hx88_90
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4595 + 10 * k := ⟨(d - 4595) / 10, by omega, by omega⟩
          exact run_sound _ 4595 k c6_88 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4655 + 10 * k := ⟨(d - 4655) / 10, by omega, by omega⟩
          exact run_sound _ 4655 k c6_89 hk
  · rcases Nat.lt_or_ge d 4895 with hx90_96 | hx90_96
    · rcases Nat.lt_or_ge d 4775 with hx90_93 | hx90_93
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4715 + 10 * k := ⟨(d - 4715) / 10, by omega, by omega⟩
        exact run_sound _ 4715 k c6_90 hk
      · rcases Nat.lt_or_ge d 4835 with hx91_93 | hx91_93
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4775 + 10 * k := ⟨(d - 4775) / 10, by omega, by omega⟩
          exact run_sound _ 4775 k c6_91 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4835 + 10 * k := ⟨(d - 4835) / 10, by omega, by omega⟩
          exact run_sound _ 4835 k c6_92 hk
    · rcases Nat.lt_or_ge d 4955 with hx93_96 | hx93_96
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4895 + 10 * k := ⟨(d - 4895) / 10, by omega, by omega⟩
        exact run_sound _ 4895 k c6_93 hk
      · rcases Nat.lt_or_ge d 5015 with hx94_96 | hx94_96
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 4955 + 10 * k := ⟨(d - 4955) / 10, by omega, by omega⟩
          exact run_sound _ 4955 k c6_94 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 5015 + 10 * k := ⟨(d - 5015) / 10, by omega, by omega⟩
          exact run_sound _ 5015 k c6_95 hk

private theorem q6_8 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5075 ≤ d) (hd : d < 5895) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 5475 with hx96_108 | hx96_108
  · rcases Nat.lt_or_ge d 5265 with hx96_102 | hx96_102
    · rcases Nat.lt_or_ge d 5135 with hx96_99 | hx96_99
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 5075 + 10 * k := ⟨(d - 5075) / 10, by omega, by omega⟩
        exact run_sound _ 5075 k c6_96 hk
      · rcases Nat.lt_or_ge d 5195 with hx97_99 | hx97_99
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 5135 + 10 * k := ⟨(d - 5135) / 10, by omega, by omega⟩
          exact run_sound _ 5135 k c6_97 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5195 + 10 * k := ⟨(d - 5195) / 10, by omega, by omega⟩
          exact run_sound _ 5195 k c6_98 hk
    · rcases Nat.lt_or_ge d 5335 with hx99_102 | hx99_102
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5265 + 10 * k := ⟨(d - 5265) / 10, by omega, by omega⟩
        exact run_sound _ 5265 k c6_99 hk
      · rcases Nat.lt_or_ge d 5405 with hx100_102 | hx100_102
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5335 + 10 * k := ⟨(d - 5335) / 10, by omega, by omega⟩
          exact run_sound _ 5335 k c6_100 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5405 + 10 * k := ⟨(d - 5405) / 10, by omega, by omega⟩
          exact run_sound _ 5405 k c6_101 hk
  · rcases Nat.lt_or_ge d 5685 with hx102_108 | hx102_108
    · rcases Nat.lt_or_ge d 5545 with hx102_105 | hx102_105
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5475 + 10 * k := ⟨(d - 5475) / 10, by omega, by omega⟩
        exact run_sound _ 5475 k c6_102 hk
      · rcases Nat.lt_or_ge d 5615 with hx103_105 | hx103_105
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5545 + 10 * k := ⟨(d - 5545) / 10, by omega, by omega⟩
          exact run_sound _ 5545 k c6_103 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5615 + 10 * k := ⟨(d - 5615) / 10, by omega, by omega⟩
          exact run_sound _ 5615 k c6_104 hk
    · rcases Nat.lt_or_ge d 5755 with hx105_108 | hx105_108
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5685 + 10 * k := ⟨(d - 5685) / 10, by omega, by omega⟩
        exact run_sound _ 5685 k c6_105 hk
      · rcases Nat.lt_or_ge d 5825 with hx106_108 | hx106_108
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5755 + 10 * k := ⟨(d - 5755) / 10, by omega, by omega⟩
          exact run_sound _ 5755 k c6_106 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5825 + 10 * k := ⟨(d - 5825) / 10, by omega, by omega⟩
          exact run_sound _ 5825 k c6_107 hk

private theorem q6_9 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5895 ≤ d) (hd : d < 6805) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 6325 with hx108_120 | hx108_120
  · rcases Nat.lt_or_ge d 6105 with hx108_114 | hx108_114
    · rcases Nat.lt_or_ge d 5965 with hx108_111 | hx108_111
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5895 + 10 * k := ⟨(d - 5895) / 10, by omega, by omega⟩
        exact run_sound _ 5895 k c6_108 hk
      · rcases Nat.lt_or_ge d 6035 with hx109_111 | hx109_111
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5965 + 10 * k := ⟨(d - 5965) / 10, by omega, by omega⟩
          exact run_sound _ 5965 k c6_109 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6035 + 10 * k := ⟨(d - 6035) / 10, by omega, by omega⟩
          exact run_sound _ 6035 k c6_110 hk
    · rcases Nat.lt_or_ge d 6175 with hx111_114 | hx111_114
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6105 + 10 * k := ⟨(d - 6105) / 10, by omega, by omega⟩
        exact run_sound _ 6105 k c6_111 hk
      · rcases Nat.lt_or_ge d 6245 with hx112_114 | hx112_114
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6175 + 10 * k := ⟨(d - 6175) / 10, by omega, by omega⟩
          exact run_sound _ 6175 k c6_112 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 6245 + 10 * k := ⟨(d - 6245) / 10, by omega, by omega⟩
          exact run_sound _ 6245 k c6_113 hk
  · rcases Nat.lt_or_ge d 6565 with hx114_120 | hx114_120
    · rcases Nat.lt_or_ge d 6405 with hx114_117 | hx114_117
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 6325 + 10 * k := ⟨(d - 6325) / 10, by omega, by omega⟩
        exact run_sound _ 6325 k c6_114 hk
      · rcases Nat.lt_or_ge d 6485 with hx115_117 | hx115_117
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 6405 + 10 * k := ⟨(d - 6405) / 10, by omega, by omega⟩
          exact run_sound _ 6405 k c6_115 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 6485 + 10 * k := ⟨(d - 6485) / 10, by omega, by omega⟩
          exact run_sound _ 6485 k c6_116 hk
    · rcases Nat.lt_or_ge d 6645 with hx117_120 | hx117_120
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 6565 + 10 * k := ⟨(d - 6565) / 10, by omega, by omega⟩
        exact run_sound _ 6565 k c6_117 hk
      · rcases Nat.lt_or_ge d 6725 with hx118_120 | hx118_120
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 6645 + 10 * k := ⟨(d - 6645) / 10, by omega, by omega⟩
          exact run_sound _ 6645 k c6_118 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 6725 + 10 * k := ⟨(d - 6725) / 10, by omega, by omega⟩
          exact run_sound _ 6725 k c6_119 hk

private theorem q6_10 {d : ℕ} (hd10 : d % 10 = 5) (hl : 6805 ≤ d) (hd : d < 7875) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 7315 with hx120_132 | hx120_132
  · rcases Nat.lt_or_ge d 7045 with hx120_126 | hx120_126
    · rcases Nat.lt_or_ge d 6885 with hx120_123 | hx120_123
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 6805 + 10 * k := ⟨(d - 6805) / 10, by omega, by omega⟩
        exact run_sound _ 6805 k c6_120 hk
      · rcases Nat.lt_or_ge d 6965 with hx121_123 | hx121_123
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 6885 + 10 * k := ⟨(d - 6885) / 10, by omega, by omega⟩
          exact run_sound _ 6885 k c6_121 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 6965 + 10 * k := ⟨(d - 6965) / 10, by omega, by omega⟩
          exact run_sound _ 6965 k c6_122 hk
    · rcases Nat.lt_or_ge d 7135 with hx123_126 | hx123_126
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 7045 + 10 * k := ⟨(d - 7045) / 10, by omega, by omega⟩
        exact run_sound _ 7045 k c6_123 hk
      · rcases Nat.lt_or_ge d 7225 with hx124_126 | hx124_126
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 7135 + 10 * k := ⟨(d - 7135) / 10, by omega, by omega⟩
          exact run_sound _ 7135 k c6_124 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 7225 + 10 * k := ⟨(d - 7225) / 10, by omega, by omega⟩
          exact run_sound _ 7225 k c6_125 hk
  · rcases Nat.lt_or_ge d 7585 with hx126_132 | hx126_132
    · rcases Nat.lt_or_ge d 7405 with hx126_129 | hx126_129
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 7315 + 10 * k := ⟨(d - 7315) / 10, by omega, by omega⟩
        exact run_sound _ 7315 k c6_126 hk
      · rcases Nat.lt_or_ge d 7495 with hx127_129 | hx127_129
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 7405 + 10 * k := ⟨(d - 7405) / 10, by omega, by omega⟩
          exact run_sound _ 7405 k c6_127 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 7495 + 10 * k := ⟨(d - 7495) / 10, by omega, by omega⟩
          exact run_sound _ 7495 k c6_128 hk
    · rcases Nat.lt_or_ge d 7675 with hx129_132 | hx129_132
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 7585 + 10 * k := ⟨(d - 7585) / 10, by omega, by omega⟩
        exact run_sound _ 7585 k c6_129 hk
      · rcases Nat.lt_or_ge d 7775 with hx130_132 | hx130_132
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7675 + 10 * k := ⟨(d - 7675) / 10, by omega, by omega⟩
          exact run_sound _ 7675 k c6_130 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7775 + 10 * k := ⟨(d - 7775) / 10, by omega, by omega⟩
          exact run_sound _ 7775 k c6_131 hk

private theorem q6_11 {d : ℕ} (hd10 : d % 10 = 5) (hl : 7875 ≤ d) (hd : d < 9185) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 8495 with hx132_144 | hx132_144
  · rcases Nat.lt_or_ge d 8175 with hx132_138 | hx132_138
    · rcases Nat.lt_or_ge d 7975 with hx132_135 | hx132_135
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7875 + 10 * k := ⟨(d - 7875) / 10, by omega, by omega⟩
        exact run_sound _ 7875 k c6_132 hk
      · rcases Nat.lt_or_ge d 8075 with hx133_135 | hx133_135
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7975 + 10 * k := ⟨(d - 7975) / 10, by omega, by omega⟩
          exact run_sound _ 7975 k c6_133 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8075 + 10 * k := ⟨(d - 8075) / 10, by omega, by omega⟩
          exact run_sound _ 8075 k c6_134 hk
    · rcases Nat.lt_or_ge d 8275 with hx135_138 | hx135_138
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8175 + 10 * k := ⟨(d - 8175) / 10, by omega, by omega⟩
        exact run_sound _ 8175 k c6_135 hk
      · rcases Nat.lt_or_ge d 8385 with hx136_138 | hx136_138
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 8275 + 10 * k := ⟨(d - 8275) / 10, by omega, by omega⟩
          exact run_sound _ 8275 k c6_136 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 8385 + 10 * k := ⟨(d - 8385) / 10, by omega, by omega⟩
          exact run_sound _ 8385 k c6_137 hk
  · rcases Nat.lt_or_ge d 8825 with hx138_144 | hx138_144
    · rcases Nat.lt_or_ge d 8605 with hx138_141 | hx138_141
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 8495 + 10 * k := ⟨(d - 8495) / 10, by omega, by omega⟩
        exact run_sound _ 8495 k c6_138 hk
      · rcases Nat.lt_or_ge d 8715 with hx139_141 | hx139_141
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 8605 + 10 * k := ⟨(d - 8605) / 10, by omega, by omega⟩
          exact run_sound _ 8605 k c6_139 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 8715 + 10 * k := ⟨(d - 8715) / 10, by omega, by omega⟩
          exact run_sound _ 8715 k c6_140 hk
    · rcases Nat.lt_or_ge d 8945 with hx141_144 | hx141_144
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 8825 + 10 * k := ⟨(d - 8825) / 10, by omega, by omega⟩
        exact run_sound _ 8825 k c6_141 hk
      · rcases Nat.lt_or_ge d 9065 with hx142_144 | hx142_144
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 8945 + 10 * k := ⟨(d - 8945) / 10, by omega, by omega⟩
          exact run_sound _ 8945 k c6_142 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 9065 + 10 * k := ⟨(d - 9065) / 10, by omega, by omega⟩
          exact run_sound _ 9065 k c6_143 hk

private theorem q6_12 {d : ℕ} (hd10 : d % 10 = 5) (hl : 9185 ≤ d) (hd : d < 10905) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 9975 with hx144_156 | hx144_156
  · rcases Nat.lt_or_ge d 9565 with hx144_150 | hx144_150
    · rcases Nat.lt_or_ge d 9305 with hx144_147 | hx144_147
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 9185 + 10 * k := ⟨(d - 9185) / 10, by omega, by omega⟩
        exact run_sound _ 9185 k c6_144 hk
      · rcases Nat.lt_or_ge d 9435 with hx145_147 | hx145_147
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 9305 + 10 * k := ⟨(d - 9305) / 10, by omega, by omega⟩
          exact run_sound _ 9305 k c6_145 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 9435 + 10 * k := ⟨(d - 9435) / 10, by omega, by omega⟩
          exact run_sound _ 9435 k c6_146 hk
    · rcases Nat.lt_or_ge d 9695 with hx147_150 | hx147_150
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 9565 + 10 * k := ⟨(d - 9565) / 10, by omega, by omega⟩
        exact run_sound _ 9565 k c6_147 hk
      · rcases Nat.lt_or_ge d 9835 with hx148_150 | hx148_150
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 9695 + 10 * k := ⟨(d - 9695) / 10, by omega, by omega⟩
          exact run_sound _ 9695 k c6_148 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 9835 + 10 * k := ⟨(d - 9835) / 10, by omega, by omega⟩
          exact run_sound _ 9835 k c6_149 hk
  · rcases Nat.lt_or_ge d 10415 with hx150_156 | hx150_156
    · rcases Nat.lt_or_ge d 10115 with hx150_153 | hx150_153
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 9975 + 10 * k := ⟨(d - 9975) / 10, by omega, by omega⟩
        exact run_sound _ 9975 k c6_150 hk
      · rcases Nat.lt_or_ge d 10265 with hx151_153 | hx151_153
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 10115 + 10 * k := ⟨(d - 10115) / 10, by omega, by omega⟩
          exact run_sound _ 10115 k c6_151 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 10265 + 10 * k := ⟨(d - 10265) / 10, by omega, by omega⟩
          exact run_sound _ 10265 k c6_152 hk
    · rcases Nat.lt_or_ge d 10575 with hx153_156 | hx153_156
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 10415 + 10 * k := ⟨(d - 10415) / 10, by omega, by omega⟩
        exact run_sound _ 10415 k c6_153 hk
      · rcases Nat.lt_or_ge d 10735 with hx154_156 | hx154_156
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 10575 + 10 * k := ⟨(d - 10575) / 10, by omega, by omega⟩
          exact run_sound _ 10575 k c6_154 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 10735 + 10 * k := ⟨(d - 10735) / 10, by omega, by omega⟩
          exact run_sound _ 10735 k c6_155 hk

private theorem q6_13 {d : ℕ} (hd10 : d % 10 = 5) (hl : 10905 ≤ d) (hd : d < 13435) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 12025 with hx156_168 | hx156_168
  · rcases Nat.lt_or_ge d 11435 with hx156_162 | hx156_162
    · rcases Nat.lt_or_ge d 11075 with hx156_159 | hx156_159
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 10905 + 10 * k := ⟨(d - 10905) / 10, by omega, by omega⟩
        exact run_sound _ 10905 k c6_156 hk
      · rcases Nat.lt_or_ge d 11255 with hx157_159 | hx157_159
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 11075 + 10 * k := ⟨(d - 11075) / 10, by omega, by omega⟩
          exact run_sound _ 11075 k c6_157 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 11255 + 10 * k := ⟨(d - 11255) / 10, by omega, by omega⟩
          exact run_sound _ 11255 k c6_158 hk
    · rcases Nat.lt_or_ge d 11625 with hx159_162 | hx159_162
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 11435 + 10 * k := ⟨(d - 11435) / 10, by omega, by omega⟩
        exact run_sound _ 11435 k c6_159 hk
      · rcases Nat.lt_or_ge d 11825 with hx160_162 | hx160_162
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 11625 + 10 * k := ⟨(d - 11625) / 10, by omega, by omega⟩
          exact run_sound _ 11625 k c6_160 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 11825 + 10 * k := ⟨(d - 11825) / 10, by omega, by omega⟩
          exact run_sound _ 11825 k c6_161 hk
  · rcases Nat.lt_or_ge d 12685 with hx162_168 | hx162_168
    · rcases Nat.lt_or_ge d 12235 with hx162_165 | hx162_165
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 12025 + 10 * k := ⟨(d - 12025) / 10, by omega, by omega⟩
        exact run_sound _ 12025 k c6_162 hk
      · rcases Nat.lt_or_ge d 12455 with hx163_165 | hx163_165
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 12235 + 10 * k := ⟨(d - 12235) / 10, by omega, by omega⟩
          exact run_sound _ 12235 k c6_163 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 23 ∧ d = 12455 + 10 * k := ⟨(d - 12455) / 10, by omega, by omega⟩
          exact run_sound _ 12455 k c6_164 hk
    · rcases Nat.lt_or_ge d 12925 with hx165_168 | hx165_168
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 24 ∧ d = 12685 + 10 * k := ⟨(d - 12685) / 10, by omega, by omega⟩
        exact run_sound _ 12685 k c6_165 hk
      · rcases Nat.lt_or_ge d 13175 with hx166_168 | hx166_168
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 25 ∧ d = 12925 + 10 * k := ⟨(d - 12925) / 10, by omega, by omega⟩
          exact run_sound _ 12925 k c6_166 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 26 ∧ d = 13175 + 10 * k := ⟨(d - 13175) / 10, by omega, by omega⟩
          exact run_sound _ 13175 k c6_167 hk

private theorem q6_14 {d : ℕ} (hd10 : d % 10 = 5) (hl : 13435 ≤ d) (hd : d < 17705) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 15275 with hx168_180 | hx168_180
  · rcases Nat.lt_or_ge d 14285 with hx168_174 | hx168_174
    · rcases Nat.lt_or_ge d 13705 with hx168_171 | hx168_171
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 27 ∧ d = 13435 + 10 * k := ⟨(d - 13435) / 10, by omega, by omega⟩
        exact run_sound _ 13435 k c6_168 hk
      · rcases Nat.lt_or_ge d 13985 with hx169_171 | hx169_171
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 28 ∧ d = 13705 + 10 * k := ⟨(d - 13705) / 10, by omega, by omega⟩
          exact run_sound _ 13705 k c6_169 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 30 ∧ d = 13985 + 10 * k := ⟨(d - 13985) / 10, by omega, by omega⟩
          exact run_sound _ 13985 k c6_170 hk
    · rcases Nat.lt_or_ge d 14595 with hx171_174 | hx171_174
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 31 ∧ d = 14285 + 10 * k := ⟨(d - 14285) / 10, by omega, by omega⟩
        exact run_sound _ 14285 k c6_171 hk
      · rcases Nat.lt_or_ge d 14925 with hx172_174 | hx172_174
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 33 ∧ d = 14595 + 10 * k := ⟨(d - 14595) / 10, by omega, by omega⟩
          exact run_sound _ 14595 k c6_172 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 35 ∧ d = 14925 + 10 * k := ⟨(d - 14925) / 10, by omega, by omega⟩
          exact run_sound _ 14925 k c6_173 hk
  · rcases Nat.lt_or_ge d 16415 with hx174_180 | hx174_180
    · rcases Nat.lt_or_ge d 15635 with hx174_177 | hx174_177
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 36 ∧ d = 15275 + 10 * k := ⟨(d - 15275) / 10, by omega, by omega⟩
        exact run_sound _ 15275 k c6_174 hk
      · rcases Nat.lt_or_ge d 16015 with hx175_177 | hx175_177
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 38 ∧ d = 15635 + 10 * k := ⟨(d - 15635) / 10, by omega, by omega⟩
          exact run_sound _ 15635 k c6_175 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 40 ∧ d = 16015 + 10 * k := ⟨(d - 16015) / 10, by omega, by omega⟩
          exact run_sound _ 16015 k c6_176 hk
    · rcases Nat.lt_or_ge d 16825 with hx177_180 | hx177_180
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 41 ∧ d = 16415 + 10 * k := ⟨(d - 16415) / 10, by omega, by omega⟩
        exact run_sound _ 16415 k c6_177 hk
      · rcases Nat.lt_or_ge d 17255 with hx178_180 | hx178_180
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 43 ∧ d = 16825 + 10 * k := ⟨(d - 16825) / 10, by omega, by omega⟩
          exact run_sound _ 16825 k c6_178 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 45 ∧ d = 17255 + 10 * k := ⟨(d - 17255) / 10, by omega, by omega⟩
          exact run_sound _ 17255 k c6_179 hk

private theorem q6_15 {d : ℕ} (hd10 : d % 10 = 5) (hl : 17705 ≤ d) (hd : d < 24185) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 20725 with hx180_192 | hx180_192
  · rcases Nat.lt_or_ge d 19145 with hx180_186 | hx180_186
    · rcases Nat.lt_or_ge d 18165 with hx180_183 | hx180_183
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 46 ∧ d = 17705 + 10 * k := ⟨(d - 17705) / 10, by omega, by omega⟩
        exact run_sound _ 17705 k c6_180 hk
      · rcases Nat.lt_or_ge d 18645 with hx181_183 | hx181_183
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 48 ∧ d = 18165 + 10 * k := ⟨(d - 18165) / 10, by omega, by omega⟩
          exact run_sound _ 18165 k c6_181 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 50 ∧ d = 18645 + 10 * k := ⟨(d - 18645) / 10, by omega, by omega⟩
          exact run_sound _ 18645 k c6_182 hk
    · rcases Nat.lt_or_ge d 19655 with hx183_186 | hx183_186
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 51 ∧ d = 19145 + 10 * k := ⟨(d - 19145) / 10, by omega, by omega⟩
        exact run_sound _ 19145 k c6_183 hk
      · rcases Nat.lt_or_ge d 20185 with hx184_186 | hx184_186
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 53 ∧ d = 19655 + 10 * k := ⟨(d - 19655) / 10, by omega, by omega⟩
          exact run_sound _ 19655 k c6_184 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 54 ∧ d = 20185 + 10 * k := ⟨(d - 20185) / 10, by omega, by omega⟩
          exact run_sound _ 20185 k c6_185 hk
  · rcases Nat.lt_or_ge d 22405 with hx186_192 | hx186_192
    · rcases Nat.lt_or_ge d 21285 with hx186_189 | hx186_189
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 56 ∧ d = 20725 + 10 * k := ⟨(d - 20725) / 10, by omega, by omega⟩
        exact run_sound _ 20725 k c6_186 hk
      · rcases Nat.lt_or_ge d 21845 with hx187_189 | hx187_189
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 56 ∧ d = 21285 + 10 * k := ⟨(d - 21285) / 10, by omega, by omega⟩
          exact run_sound _ 21285 k c6_187 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 56 ∧ d = 21845 + 10 * k := ⟨(d - 21845) / 10, by omega, by omega⟩
          exact run_sound _ 21845 k c6_188 hk
    · rcases Nat.lt_or_ge d 22985 with hx189_192 | hx189_192
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 58 ∧ d = 22405 + 10 * k := ⟨(d - 22405) / 10, by omega, by omega⟩
        exact run_sound _ 22405 k c6_189 hk
      · rcases Nat.lt_or_ge d 23585 with hx190_192 | hx190_192
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 60 ∧ d = 22985 + 10 * k := ⟨(d - 22985) / 10, by omega, by omega⟩
          exact run_sound _ 22985 k c6_190 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 60 ∧ d = 23585 + 10 * k := ⟨(d - 23585) / 10, by omega, by omega⟩
          exact run_sound _ 23585 k c6_191 hk

private theorem q6_16 {d : ℕ} (hd10 : d % 10 = 5) (hl : 24185 ≤ d) (hd : d < 31695) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 27875 with hx192_204 | hx192_204
  · rcases Nat.lt_or_ge d 26015 with hx192_198 | hx192_198
    · rcases Nat.lt_or_ge d 24785 with hx192_195 | hx192_195
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 60 ∧ d = 24185 + 10 * k := ⟨(d - 24185) / 10, by omega, by omega⟩
        exact run_sound _ 24185 k c6_192 hk
      · rcases Nat.lt_or_ge d 25395 with hx193_195 | hx193_195
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 61 ∧ d = 24785 + 10 * k := ⟨(d - 24785) / 10, by omega, by omega⟩
          exact run_sound _ 24785 k c6_193 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 62 ∧ d = 25395 + 10 * k := ⟨(d - 25395) / 10, by omega, by omega⟩
          exact run_sound _ 25395 k c6_194 hk
    · rcases Nat.lt_or_ge d 26625 with hx195_198 | hx195_198
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 61 ∧ d = 26015 + 10 * k := ⟨(d - 26015) / 10, by omega, by omega⟩
        exact run_sound _ 26015 k c6_195 hk
      · rcases Nat.lt_or_ge d 27245 with hx196_198 | hx196_198
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 62 ∧ d = 26625 + 10 * k := ⟨(d - 26625) / 10, by omega, by omega⟩
          exact run_sound _ 26625 k c6_196 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 63 ∧ d = 27245 + 10 * k := ⟨(d - 27245) / 10, by omega, by omega⟩
          exact run_sound _ 27245 k c6_197 hk
  · rcases Nat.lt_or_ge d 29775 with hx198_204 | hx198_204
    · rcases Nat.lt_or_ge d 28505 with hx198_201 | hx198_201
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 63 ∧ d = 27875 + 10 * k := ⟨(d - 27875) / 10, by omega, by omega⟩
        exact run_sound _ 27875 k c6_198 hk
      · rcases Nat.lt_or_ge d 29135 with hx199_201 | hx199_201
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 63 ∧ d = 28505 + 10 * k := ⟨(d - 28505) / 10, by omega, by omega⟩
          exact run_sound _ 28505 k c6_199 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 29135 + 10 * k := ⟨(d - 29135) / 10, by omega, by omega⟩
          exact run_sound _ 29135 k c6_200 hk
    · rcases Nat.lt_or_ge d 30415 with hx201_204 | hx201_204
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 29775 + 10 * k := ⟨(d - 29775) / 10, by omega, by omega⟩
        exact run_sound _ 29775 k c6_201 hk
      · rcases Nat.lt_or_ge d 31055 with hx202_204 | hx202_204
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 30415 + 10 * k := ⟨(d - 30415) / 10, by omega, by omega⟩
          exact run_sound _ 30415 k c6_202 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 31055 + 10 * k := ⟨(d - 31055) / 10, by omega, by omega⟩
          exact run_sound _ 31055 k c6_203 hk

private theorem q6_17 {d : ℕ} (hd10 : d % 10 = 5) (hl : 31695 ≤ d) (hd : d < 39375) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 35535 with hx204_216 | hx204_216
  · rcases Nat.lt_or_ge d 33615 with hx204_210 | hx204_210
    · rcases Nat.lt_or_ge d 32335 with hx204_207 | hx204_207
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 31695 + 10 * k := ⟨(d - 31695) / 10, by omega, by omega⟩
        exact run_sound _ 31695 k c6_204 hk
      · rcases Nat.lt_or_ge d 32975 with hx205_207 | hx205_207
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 32335 + 10 * k := ⟨(d - 32335) / 10, by omega, by omega⟩
          exact run_sound _ 32335 k c6_205 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 32975 + 10 * k := ⟨(d - 32975) / 10, by omega, by omega⟩
          exact run_sound _ 32975 k c6_206 hk
    · rcases Nat.lt_or_ge d 34255 with hx207_210 | hx207_210
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 33615 + 10 * k := ⟨(d - 33615) / 10, by omega, by omega⟩
        exact run_sound _ 33615 k c6_207 hk
      · rcases Nat.lt_or_ge d 34895 with hx208_210 | hx208_210
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 34255 + 10 * k := ⟨(d - 34255) / 10, by omega, by omega⟩
          exact run_sound _ 34255 k c6_208 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 34895 + 10 * k := ⟨(d - 34895) / 10, by omega, by omega⟩
          exact run_sound _ 34895 k c6_209 hk
  · rcases Nat.lt_or_ge d 37455 with hx210_216 | hx210_216
    · rcases Nat.lt_or_ge d 36175 with hx210_213 | hx210_213
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 35535 + 10 * k := ⟨(d - 35535) / 10, by omega, by omega⟩
        exact run_sound _ 35535 k c6_210 hk
      · rcases Nat.lt_or_ge d 36815 with hx211_213 | hx211_213
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 36175 + 10 * k := ⟨(d - 36175) / 10, by omega, by omega⟩
          exact run_sound _ 36175 k c6_211 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 36815 + 10 * k := ⟨(d - 36815) / 10, by omega, by omega⟩
          exact run_sound _ 36815 k c6_212 hk
    · rcases Nat.lt_or_ge d 38095 with hx213_216 | hx213_216
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 37455 + 10 * k := ⟨(d - 37455) / 10, by omega, by omega⟩
        exact run_sound _ 37455 k c6_213 hk
      · rcases Nat.lt_or_ge d 38735 with hx214_216 | hx214_216
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 38095 + 10 * k := ⟨(d - 38095) / 10, by omega, by omega⟩
          exact run_sound _ 38095 k c6_214 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 38735 + 10 * k := ⟨(d - 38735) / 10, by omega, by omega⟩
          exact run_sound _ 38735 k c6_215 hk

private theorem q6_18 {d : ℕ} (hd10 : d % 10 = 5) (hl : 39375 ≤ d) (hd : d < 47055) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 43215 with hx216_228 | hx216_228
  · rcases Nat.lt_or_ge d 41295 with hx216_222 | hx216_222
    · rcases Nat.lt_or_ge d 40015 with hx216_219 | hx216_219
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 39375 + 10 * k := ⟨(d - 39375) / 10, by omega, by omega⟩
        exact run_sound _ 39375 k c6_216 hk
      · rcases Nat.lt_or_ge d 40655 with hx217_219 | hx217_219
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 40015 + 10 * k := ⟨(d - 40015) / 10, by omega, by omega⟩
          exact run_sound _ 40015 k c6_217 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 40655 + 10 * k := ⟨(d - 40655) / 10, by omega, by omega⟩
          exact run_sound _ 40655 k c6_218 hk
    · rcases Nat.lt_or_ge d 41935 with hx219_222 | hx219_222
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 41295 + 10 * k := ⟨(d - 41295) / 10, by omega, by omega⟩
        exact run_sound _ 41295 k c6_219 hk
      · rcases Nat.lt_or_ge d 42575 with hx220_222 | hx220_222
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 41935 + 10 * k := ⟨(d - 41935) / 10, by omega, by omega⟩
          exact run_sound _ 41935 k c6_220 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 42575 + 10 * k := ⟨(d - 42575) / 10, by omega, by omega⟩
          exact run_sound _ 42575 k c6_221 hk
  · rcases Nat.lt_or_ge d 45135 with hx222_228 | hx222_228
    · rcases Nat.lt_or_ge d 43855 with hx222_225 | hx222_225
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 43215 + 10 * k := ⟨(d - 43215) / 10, by omega, by omega⟩
        exact run_sound _ 43215 k c6_222 hk
      · rcases Nat.lt_or_ge d 44495 with hx223_225 | hx223_225
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 43855 + 10 * k := ⟨(d - 43855) / 10, by omega, by omega⟩
          exact run_sound _ 43855 k c6_223 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 44495 + 10 * k := ⟨(d - 44495) / 10, by omega, by omega⟩
          exact run_sound _ 44495 k c6_224 hk
    · rcases Nat.lt_or_ge d 45775 with hx225_228 | hx225_228
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 45135 + 10 * k := ⟨(d - 45135) / 10, by omega, by omega⟩
        exact run_sound _ 45135 k c6_225 hk
      · rcases Nat.lt_or_ge d 46415 with hx226_228 | hx226_228
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 45775 + 10 * k := ⟨(d - 45775) / 10, by omega, by omega⟩
          exact run_sound _ 45775 k c6_226 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 46415 + 10 * k := ⟨(d - 46415) / 10, by omega, by omega⟩
          exact run_sound _ 46415 k c6_227 hk

private theorem q6_19 {d : ℕ} (hd10 : d % 10 = 5) (hl : 47055 ≤ d) (hd : d < 54735) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 50895 with hx228_240 | hx228_240
  · rcases Nat.lt_or_ge d 48975 with hx228_234 | hx228_234
    · rcases Nat.lt_or_ge d 47695 with hx228_231 | hx228_231
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 47055 + 10 * k := ⟨(d - 47055) / 10, by omega, by omega⟩
        exact run_sound _ 47055 k c6_228 hk
      · rcases Nat.lt_or_ge d 48335 with hx229_231 | hx229_231
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 47695 + 10 * k := ⟨(d - 47695) / 10, by omega, by omega⟩
          exact run_sound _ 47695 k c6_229 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 48335 + 10 * k := ⟨(d - 48335) / 10, by omega, by omega⟩
          exact run_sound _ 48335 k c6_230 hk
    · rcases Nat.lt_or_ge d 49615 with hx231_234 | hx231_234
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 48975 + 10 * k := ⟨(d - 48975) / 10, by omega, by omega⟩
        exact run_sound _ 48975 k c6_231 hk
      · rcases Nat.lt_or_ge d 50255 with hx232_234 | hx232_234
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 49615 + 10 * k := ⟨(d - 49615) / 10, by omega, by omega⟩
          exact run_sound _ 49615 k c6_232 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 50255 + 10 * k := ⟨(d - 50255) / 10, by omega, by omega⟩
          exact run_sound _ 50255 k c6_233 hk
  · rcases Nat.lt_or_ge d 52815 with hx234_240 | hx234_240
    · rcases Nat.lt_or_ge d 51535 with hx234_237 | hx234_237
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 50895 + 10 * k := ⟨(d - 50895) / 10, by omega, by omega⟩
        exact run_sound _ 50895 k c6_234 hk
      · rcases Nat.lt_or_ge d 52175 with hx235_237 | hx235_237
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 51535 + 10 * k := ⟨(d - 51535) / 10, by omega, by omega⟩
          exact run_sound _ 51535 k c6_235 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 52175 + 10 * k := ⟨(d - 52175) / 10, by omega, by omega⟩
          exact run_sound _ 52175 k c6_236 hk
    · rcases Nat.lt_or_ge d 53455 with hx237_240 | hx237_240
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 52815 + 10 * k := ⟨(d - 52815) / 10, by omega, by omega⟩
        exact run_sound _ 52815 k c6_237 hk
      · rcases Nat.lt_or_ge d 54095 with hx238_240 | hx238_240
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 53455 + 10 * k := ⟨(d - 53455) / 10, by omega, by omega⟩
          exact run_sound _ 53455 k c6_238 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 54095 + 10 * k := ⟨(d - 54095) / 10, by omega, by omega⟩
          exact run_sound _ 54095 k c6_239 hk

private theorem q6_20 {d : ℕ} (hd10 : d % 10 = 5) (hl : 54735 ≤ d) (hd : d < 60845) :
    ∃ w, rowb (g6 d) 6 d cl6 w = true := by
  rcases Nat.lt_or_ge d 57935 with hx240_250 | hx240_250
  · rcases Nat.lt_or_ge d 56015 with hx240_245 | hx240_245
    · rcases Nat.lt_or_ge d 55375 with hx240_242 | hx240_242
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 54735 + 10 * k := ⟨(d - 54735) / 10, by omega, by omega⟩
        exact run_sound _ 54735 k c6_240 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 55375 + 10 * k := ⟨(d - 55375) / 10, by omega, by omega⟩
        exact run_sound _ 55375 k c6_241 hk
    · rcases Nat.lt_or_ge d 56655 with hx242_245 | hx242_245
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 56015 + 10 * k := ⟨(d - 56015) / 10, by omega, by omega⟩
        exact run_sound _ 56015 k c6_242 hk
      · rcases Nat.lt_or_ge d 57295 with hx243_245 | hx243_245
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 56655 + 10 * k := ⟨(d - 56655) / 10, by omega, by omega⟩
          exact run_sound _ 56655 k c6_243 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 57295 + 10 * k := ⟨(d - 57295) / 10, by omega, by omega⟩
          exact run_sound _ 57295 k c6_244 hk
  · rcases Nat.lt_or_ge d 59215 with hx245_250 | hx245_250
    · rcases Nat.lt_or_ge d 58575 with hx245_247 | hx245_247
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 57935 + 10 * k := ⟨(d - 57935) / 10, by omega, by omega⟩
        exact run_sound _ 57935 k c6_245 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 58575 + 10 * k := ⟨(d - 58575) / 10, by omega, by omega⟩
        exact run_sound _ 58575 k c6_246 hk
    · rcases Nat.lt_or_ge d 59855 with hx247_250 | hx247_250
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 59215 + 10 * k := ⟨(d - 59215) / 10, by omega, by omega⟩
        exact run_sound _ 59215 k c6_247 hk
      · rcases Nat.lt_or_ge d 60495 with hx248_250 | hx248_250
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 59855 + 10 * k := ⟨(d - 59855) / 10, by omega, by omega⟩
          exact run_sound _ 59855 k c6_248 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 35 ∧ d = 60495 + 10 * k := ⟨(d - 60495) / 10, by omega, by omega⟩
          exact run_sound _ 60495 k c6_249 hk

theorem r6 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((6 - 1) * d - 1) ^ 2) (h1 : 10 ^ 23 ≤ pr 6 a d) (h2 : pr 6 a d < 10 ^ 26) :
    ¬ IsPalindrome (pr 6 a d) := by
  have hd : d < 60845 := step_lt ha (by decide +kernel) h2
  have key : ∃ w, rowb (g6 d) 6 d cl6 w = true := by
    rcases Nat.lt_or_ge d 6805 with hx0_21 | hx0_21
    · rcases Nat.lt_or_ge d 3045 with hx0_10 | hx0_10
      · rcases Nat.lt_or_ge d 1245 with hx0_5 | hx0_5
        · rcases Nat.lt_or_ge d 645 with hx0_2 | hx0_2
          · exact q6_0 hd10 (by omega) (by omega)
          · exact q6_1 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 1845 with hx2_5 | hx2_5
          · exact q6_2 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 2445 with hx3_5 | hx3_5
            · exact q6_3 hd10 (by omega) (by omega)
            · exact q6_4 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 4355 with hx5_10 | hx5_10
        · rcases Nat.lt_or_ge d 3645 with hx5_7 | hx5_7
          · exact q6_5 hd10 (by omega) (by omega)
          · exact q6_6 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 5075 with hx7_10 | hx7_10
          · exact q6_7 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 5895 with hx8_10 | hx8_10
            · exact q6_8 hd10 (by omega) (by omega)
            · exact q6_9 hd10 (by omega) (by omega)
    · rcases Nat.lt_or_ge d 17705 with hx10_21 | hx10_21
      · rcases Nat.lt_or_ge d 9185 with hx10_15 | hx10_15
        · rcases Nat.lt_or_ge d 7875 with hx10_12 | hx10_12
          · exact q6_10 hd10 (by omega) (by omega)
          · exact q6_11 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 10905 with hx12_15 | hx12_15
          · exact q6_12 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 13435 with hx13_15 | hx13_15
            · exact q6_13 hd10 (by omega) (by omega)
            · exact q6_14 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 39375 with hx15_21 | hx15_21
        · rcases Nat.lt_or_ge d 24185 with hx15_18 | hx15_18
          · exact q6_15 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 31695 with hx16_18 | hx16_18
            · exact q6_16 hd10 (by omega) (by omega)
            · exact q6_17 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 47055 with hx18_21 | hx18_21
          · exact q6_18 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 54735 with hx19_21 | hx19_21
            · exact q6_19 hd10 (by omega) (by omega)
            · exact q6_20 hd10 (by omega) (by omega)
  obtain ⟨w, hrow⟩ := key
  exact fin_sound e6 cov6 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro a d ha hd10 ha5 hw P h1 h2 hpal
  change 10 ^ 23 ≤ ∏ i ∈ range 6, (a + i * d) at h1
  change ∏ i ∈ range 6, (a + i * d) < 10 ^ 26 at h2
  change IsPalindrome (∏ i ∈ range 6, (a + i * d)) at hpal
  rw [← pr_eq] at h1 h2 hpal
  exact r6 ha hd10 ha5 hw h1 h2 hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1.result
