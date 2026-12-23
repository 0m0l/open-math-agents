import OMAReductions.R_oeis_a293663_R1
import Mathlib

/-!
Permutable (absolute) primes with at least four digits (Mavlo 1995, Theorems 1 and 2).

Let `n > 999` be a non-repunit all of whose digit permutations are prime.
* Every digit lies in `{1, 3, 7, 9}` (put an even digit, `0` or `5` in the units place).
* A repdigit `aa...a` with `a ∈ {3, 7, 9}` is divisible by `a`.
* If three distinct digits occur, or two digits occur at least twice each, then five of the
  digits can be arranged in the low places so that the number is divisible by `7` or by `13`,
  whatever the remaining digits are (a kernel check over all such five-digit patterns);
  with exactly four digits some arrangement has a small factor (kernel check).
* Otherwise the digits are `b` once and `a` otherwise. For `m < 28` digits some arrangement
  has a factor below `152` (kernel check). For `m ≥ 28` and `p ∈ {17, 19, 23, 29}`, if
  `p - 1 ∤ m` then a suitable position of `b` gives a multiple of `p` (residue computation
  in `ZMod p`), so `16, 18, 22, 28 ∣ m` and hence `11088 ∣ m`.
The repdigit and near-repdigit bookkeeping uses the lemmas `repdigit_sum`, `near_perm` and
`one_exception_sum` of reductions/oeis-a293663.R1.lean through the import on line 1.
-/

namespace OMA.P_oeis_a293663_R1_H1

open OMA.S_oeis_a293663 OMA.R_oeis_a293663_R1

def DL : List ℕ := [1, 3, 7, 9]

def covp (s : List ℕ) (p : ℕ) : Bool :=
  (List.range p).all (fun r => (List.permutations' s).any
    (fun w => (Nat.ofDigits 10 w + 100000 * r) % p == 0 && decide (p < Nat.ofDigits 10 w)))

def cov (s : List ℕ) : Bool := covp s 7 || covp s 13

def hasDiv (v : ℕ) : Bool :=
  (List.range 152).any (fun q => decide (1 < q) && decide (q < v) && v % q == 0)

def comp (s : List ℕ) : Bool := (List.permutations' s).any (fun w => hasDiv (Nat.ofDigits 10 w))

def nearv (m a b j : ℕ) : ℕ :=
  Nat.ofDigits 10 (List.replicate j a ++ b :: List.replicate (m - 1 - j) a)

def Rz (p r : ℕ) : ZMod p := ∑ i ∈ Finset.range r, (10 : ZMod p) ^ i

theorem chk5 : (DL.all fun a => DL.all fun b => DL.all fun c => DL.all fun x => DL.all fun y =>
    !(a != b && a != c && b != c) || cov [a, b, c, x, y]) = true := by
  decide +kernel

theorem chk5b : (DL.all fun a => DL.all fun b => DL.all fun x =>
    !(a != b) || cov [a, b, a, b, x]) = true := by
  decide +kernel

theorem chk4 : (DL.all fun a => DL.all fun b => DL.all fun c => DL.all fun x =>
    !(a != b && a != c && b != c) || comp [a, b, c, x]) = true := by
  decide +kernel

theorem chk4b : (DL.all fun a => DL.all fun b =>
    !(a != b) || comp [a, b, a, b]) = true := by
  decide +kernel

theorem chkS : ((List.range 28).all fun m => DL.all fun a => DL.all fun b =>
    !(decide (4 ≤ m) && a != b) || (List.range m).any fun j => hasDiv (nearv m a b j)) = true := by
  decide +kernel

theorem chkZ17 : ∀ r : Fin 16, r.val ≠ 0 → ∀ a ∈ DL, ∀ b ∈ DL, a ≠ b →
    ∃ j : Fin 16, (a : ZMod 17) * (Rz 17 r.val - 10 ^ j.val) + b * 10 ^ j.val = 0 := by
  decide +kernel

theorem chkZ19 : ∀ r : Fin 18, r.val ≠ 0 → ∀ a ∈ DL, ∀ b ∈ DL, a ≠ b →
    ∃ j : Fin 18, (a : ZMod 19) * (Rz 19 r.val - 10 ^ j.val) + b * 10 ^ j.val = 0 := by
  decide +kernel

theorem chkZ23 : ∀ r : Fin 22, r.val ≠ 0 → ∀ a ∈ DL, ∀ b ∈ DL, a ≠ b →
    ∃ j : Fin 22, (a : ZMod 23) * (Rz 23 r.val - 10 ^ j.val) + b * 10 ^ j.val = 0 := by
  decide +kernel

theorem chkZ29 : ∀ r : Fin 28, r.val ≠ 0 → ∀ a ∈ DL, ∀ b ∈ DL, a ≠ b →
    ∃ j : Fin 28, (a : ZMod 29) * (Rz 29 r.val - 10 ^ j.val) + b * 10 ^ j.val = 0 := by
  decide +kernel

theorem mem_DL {d : ℕ} : d ∈ DL ↔ d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 := by
  simp [DL]

theorem hasDiv_sound {v : ℕ} (h : hasDiv v = true) : ¬ v.Prime := by
  unfold hasDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨q, -, hq⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  intro hp
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

theorem kill_comp {s : List ℕ} (hc : comp s = true)
    (hall : ∀ w : List ℕ, w.Perm s → (Nat.ofDigits 10 w).Prime) : False := by
  unfold comp at hc
  rw [List.any_eq_true] at hc
  obtain ⟨w, hw, hd⟩ := hc
  exact hasDiv_sound hd (hall w (List.mem_permutations'.1 hw))

theorem covp_sound {s : List ℕ} {p : ℕ} (h : covp s p = true) (r : ℕ) (hr : r < p) :
    ∃ w, w.Perm s ∧ (Nat.ofDigits 10 w + 100000 * r) % p = 0 ∧ p < Nat.ofDigits 10 w := by
  unfold covp at h
  rw [List.all_eq_true] at h
  have h' := h r (List.mem_range.2 hr)
  rw [List.any_eq_true] at h'
  obtain ⟨w, hw, hd⟩ := h'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  exact ⟨w, List.mem_permutations'.1 hw, hd.1, hd.2⟩

theorem kill_covp {s t : List ℕ} {p : ℕ} (hs : s.length = 5) (hp1 : 1 < p) (hc : covp s p = true)
    (hall : ∀ w : List ℕ, w.Perm (s ++ t) → (Nat.ofDigits 10 w).Prime) : False := by
  obtain ⟨w, hw, hmod, hlt⟩ := covp_sound hc (Nat.ofDigits 10 t % p) (Nat.mod_lt _ (by omega))
  have hpr := hall (w ++ t) (hw.append_right t)
  rw [Nat.ofDigits_append, hw.length_eq, hs] at hpr
  have hme : (Nat.ofDigits 10 w + 100000 * (Nat.ofDigits 10 t % p)) ≡
      (Nat.ofDigits 10 w + 100000 * Nat.ofDigits 10 t) [MOD p] :=
    ((Nat.mod_modEq (Nat.ofDigits 10 t) p).mul_left 100000).add_left _
  have hz : (Nat.ofDigits 10 w + 10 ^ 5 * Nat.ofDigits 10 t) % p = 0 := by
    have := hme.symm
    unfold Nat.ModEq at this
    norm_num only at this ⊢
    omega
  rcases hpr.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hz) with h | h
  · omega
  · have : Nat.ofDigits 10 w ≤ Nat.ofDigits 10 w + 10 ^ 5 * Nat.ofDigits 10 t := Nat.le_add_right _ _
    omega

theorem kill_cov {s t : List ℕ} (hs : s.length = 5) (hc : cov s = true)
    (hall : ∀ w : List ℕ, w.Perm (s ++ t) → (Nat.ofDigits 10 w).Prime) : False := by
  unfold cov at hc
  rcases Bool.or_eq_true_iff.1 hc with h | h
  · exact kill_covp hs (by norm_num) h hall
  · exact kill_covp hs (by norm_num) h hall

theorem cov5 {a b c x y : ℕ} (ha : a ∈ DL) (hb : b ∈ DL) (hc : c ∈ DL) (hx : x ∈ DL) (hy : y ∈ DL)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : cov [a, b, c, x, y] = true := by
  have h := chk5
  simp only [List.all_eq_true] at h
  have h' := h a ha b hb c hc x hx y hy
  rw [show (a != b) = true from bne_iff_ne.2 hab, show (a != c) = true from bne_iff_ne.2 hac,
    show (b != c) = true from bne_iff_ne.2 hbc] at h'
  simpa using h'

theorem cov5b {a b x : ℕ} (ha : a ∈ DL) (hb : b ∈ DL) (hx : x ∈ DL)
    (hab : a ≠ b) : cov [a, b, a, b, x] = true := by
  have h := chk5b
  simp only [List.all_eq_true] at h
  have h' := h a ha b hb x hx
  rw [show (a != b) = true from bne_iff_ne.2 hab] at h'
  simpa using h'

theorem comp4 {a b c x : ℕ} (ha : a ∈ DL) (hb : b ∈ DL) (hc : c ∈ DL) (hx : x ∈ DL)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : comp [a, b, c, x] = true := by
  have h := chk4
  simp only [List.all_eq_true] at h
  have h' := h a ha b hb c hc x hx
  rw [show (a != b) = true from bne_iff_ne.2 hab, show (a != c) = true from bne_iff_ne.2 hac,
    show (b != c) = true from bne_iff_ne.2 hbc] at h'
  simpa using h'

theorem comp4b {a b : ℕ} (ha : a ∈ DL) (hb : b ∈ DL) (hab : a ≠ b) : comp [a, b, a, b] = true := by
  have h := chk4b
  simp only [List.all_eq_true] at h
  have h' := h a ha b hb
  rw [show (a != b) = true from bne_iff_ne.2 hab] at h'
  simpa using h'

/-- Residue step: if `p - 1 ∤ m`, some position of the exceptional digit gives a multiple of `p`. -/
theorem divp (p : ℕ) (hpp : p.Prime) (hp100 : p < 100) (h9 : (9 : ZMod p) ≠ 0)
    (hpow : (10 : ZMod p) ^ (p - 1) = 1)
    (hchk : ∀ r < p - 1, r ≠ 0 → ∀ a ∈ DL, ∀ b ∈ DL, a ≠ b →
      ∃ j < p - 1, (a : ZMod p) * (Rz p r - 10 ^ j) + b * 10 ^ j = 0)
    {m a b : ℕ} (hm : p - 1 ≤ m) (hm4 : 4 ≤ m) (ha : a ∈ DL) (hb : b ∈ DL) (hab : a ≠ b)
    (hj : ∀ j < m, (nearv m a b j).Prime) : (p - 1) ∣ m := by
  have hpf : Fact p.Prime := ⟨hpp⟩
  have hp2 := hpp.two_le
  by_contra hnd
  set r := m % (p - 1) with hr
  have hr0 : r ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hrlt : r < p - 1 := Nat.mod_lt _ (by omega)
  obtain ⟨j, hjlt, hz⟩ := hchk r hrlt hr0 a ha b hb hab
  have hjm : j < m := by omega
  have hpr := hj j hjm
  unfold nearv at hpr
  rw [one_exception_sum a b m j hjm] at hpr
  set S := ∑ i ∈ (Finset.range m).erase j, 10 ^ i with hSdef
  -- the full repunit modulo p
  have hRm : (∑ i ∈ Finset.range m, (10 : ZMod p) ^ i) = Rz p r := by
    have e1 := geom_sum_mul (10 : ZMod p) m
    have e2 := geom_sum_mul (10 : ZMod p) r
    have hpw : (10 : ZMod p) ^ m = 10 ^ r := by
      conv_lhs => rw [← Nat.div_add_mod m (p - 1), pow_add, pow_mul, hpow, one_pow, one_mul]
    have h91 : (10 : ZMod p) - 1 = 9 := by norm_num
    rw [h91] at e1 e2
    unfold Rz
    apply mul_right_cancel₀ h9
    rw [e1, e2, hpw]
  have hS : ((S : ℕ) : ZMod p) = Rz p r - 10 ^ j := by
    have e := Finset.add_sum_erase (Finset.range m) (fun i => 10 ^ i) (Finset.mem_range.2 hjm)
    have e' := congrArg (Nat.cast : ℕ → ZMod p) e
    push_cast at e'
    rw [hSdef]
    push_cast
    rw [← hRm, ← e']
    ring
  have hdvd : p ∣ a * S + b * 10 ^ j := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hS]
    exact hz
  have h100 : 100 ≤ S := by
    by_cases hj2 : j = 2
    · have hi : 3 ∈ (Finset.range m).erase j := by simp; omega
      have := Finset.single_le_sum (f := fun i => 10 ^ i) (fun i _ => Nat.zero_le _) hi
      norm_num at this
      omega
    · have hi : 2 ∈ (Finset.range m).erase j := by simp; omega
      have := Finset.single_le_sum (f := fun i => 10 ^ i) (fun i _ => Nat.zero_le _) hi
      norm_num at this
      omega
  have ha1 : 1 ≤ a := by rcases mem_DL.1 ha with h | h | h | h <;> omega
  have hbig : 100 ≤ a * S + b * 10 ^ j := by
    have : S ≤ a * S := Nat.le_mul_of_pos_left S ha1
    omega
  rcases hpr.eq_one_or_self_of_dvd p hdvd with h | h <;> omega

theorem nearrep {n m a b : ℕ} (hm : 4 ≤ m) (ha : a ∈ DL) (hb : b ∈ DL) (hab : a ≠ b)
    (hp : (Nat.digits 10 n).Perm (b :: List.replicate (m - 1) a))
    (hall : ∀ w : List ℕ, w.Perm (Nat.digits 10 n) → (Nat.ofDigits 10 w).Prime) :
    11088 ∣ m := by
  have hj : ∀ j < m, (nearv m a b j).Prime := fun j hj => hall _ (near_perm hp j hj)
  by_cases hsm : m < 28
  · exfalso
    have h := chkS
    simp only [List.all_eq_true] at h
    have h' := h m (List.mem_range.2 hsm) a ha b hb
    rw [show (a != b) = true from bne_iff_ne.2 hab, show decide (4 ≤ m) = true from
      decide_eq_true hm] at h'
    simp only [Bool.and_true, Bool.not_true, Bool.false_or, List.any_eq_true,
      List.mem_range] at h'
    obtain ⟨j, hjm, hd⟩ := h'
    exact hasDiv_sound hd (hj j hjm)
  · push Not at hsm
    have h17 : (17 - 1) ∣ m := by
      refine divp 17 (by norm_num) (by norm_num) (by decide) (by decide) ?_ (by omega) hm ha hb hab hj
      intro r hr hr0 a ha b hb hab
      obtain ⟨j, hj⟩ := chkZ17 ⟨r, hr⟩ hr0 a ha b hb hab
      exact ⟨j.val, j.isLt, hj⟩
    have h19 : (19 - 1) ∣ m := by
      refine divp 19 (by norm_num) (by norm_num) (by decide) (by decide) ?_ (by omega) hm ha hb hab hj
      intro r hr hr0 a ha b hb hab
      obtain ⟨j, hj⟩ := chkZ19 ⟨r, hr⟩ hr0 a ha b hb hab
      exact ⟨j.val, j.isLt, hj⟩
    have h23 : (23 - 1) ∣ m := by
      refine divp 23 (by norm_num) (by norm_num) (by decide) (by decide) ?_ (by omega) hm ha hb hab hj
      intro r hr hr0 a ha b hb hab
      obtain ⟨j, hj⟩ := chkZ23 ⟨r, hr⟩ hr0 a ha b hb hab
      exact ⟨j.val, j.isLt, hj⟩
    have h29 : (29 - 1) ∣ m := by
      refine divp 29 (by norm_num) (by norm_num) (by decide) (by decide) ?_ (by omega) hm ha hb hab hj
      intro r hr hr0 a ha b hb hab
      obtain ⟨j, hj⟩ := chkZ29 ⟨r, hr⟩ hr0 a ha b hb hab
      exact ⟨j.val, j.isLt, hj⟩
    norm_num at h17 h19 h23 h29
    omega

end OMA.P_oeis_a293663_R1_H1

open OMA.P_oeis_a293663_R1_H1 OMA.S_oeis_a293663 OMA.R_oeis_a293663_R1

theorem OMA.solution : OMA.R_oeis_a293663_R1.H1 := by
  intro n hn hrep hall
  show 11088 ∣ (Nat.digits 10 n).length ∧ _
  have hnp : n.Prime := by
    have := hall (Nat.digits 10 n) (List.Perm.refl _)
    rwa [Nat.ofDigits_digits] at this
  have hm4 : 4 ≤ (Nat.digits 10 n).length := by
    have := (Nat.lt_digits_length_iff (k := 3) (by norm_num : 1 < 10) n).2 (by norm_num; omega)
    omega
  set L := Nat.digits 10 n with hL
  set m := L.length with hm
  -- every digit is 1, 3, 7 or 9
  have hD : ∀ d ∈ L, d ∈ DL := by
    intro d hd
    have hlt : d < 10 := Nat.digits_lt_base (by norm_num) hd
    have hp1 := hall (d :: L.erase d) (List.perm_cons_erase hd).symm
    rw [Nat.ofDigits_cons] at hp1
    have hp2 := hall (L.erase d ++ [d])
      ((List.perm_append_singleton d _).trans (List.perm_cons_erase hd).symm)
    rw [Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_erase_of_mem hd] at hp2
    try simp only [← hm] at hp2
    by_contra hnot
    rw [mem_DL] at hnot
    have h25 : 2 ∣ d + 10 * Nat.ofDigits 10 (L.erase d) ∨
        5 ∣ d + 10 * Nat.ofDigits 10 (L.erase d) := by omega
    have hX : Nat.ofDigits 10 (L.erase d) = 0 := by
      rcases h25 with h | h
      · rcases hp1.eq_one_or_self_of_dvd _ h with h' | h' <;> omega
      · rcases hp1.eq_one_or_self_of_dvd _ h with h' | h' <;> omega
    rw [hX, zero_add] at hp2
    have h10 : 10 ≤ 10 ^ (m - 1) := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ∣ 10 ^ (m - 1) * d :=
      Dvd.dvd.mul_right (dvd_pow (by norm_num : 2 ∣ 10) (by omega)) d
    rcases hp2.eq_one_or_self_of_dvd _ h2 with h' | h'
    · omega
    · rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · rw [hd0, mul_zero] at h'; omega
      · have : 10 ^ (m - 1) ≤ 10 ^ (m - 1) * d := Nat.le_mul_of_pos_right _ hd0
        omega
  obtain ⟨a, ha⟩ : ∃ a, a ∈ L := List.exists_mem_of_length_pos (by omega)
  have haD := hD a ha
  by_cases hrd : ∀ x ∈ L, x = a
  · -- a repdigit
    exfalso
    have hLr : L = List.replicate m a := List.eq_replicate_iff.2 ⟨rfl, hrd⟩
    have hn' : n = a * ∑ i ∈ Finset.range m, 10 ^ i := by
      rw [← repdigit_sum, ← hLr, hL, Nat.ofDigits_digits]
    rcases mem_DL.1 haD with h | h | h | h
    · exact hrep ⟨by omega, fun d hd => (hrd d hd).trans h⟩
    all_goals
      have hdv : a ∣ n := ⟨_, hn'⟩
      rcases hnp.eq_one_or_self_of_dvd a hdv with h' | h' <;> omega
  push Not at hrd
  obtain ⟨b, hb, hba⟩ := hrd
  have hbD := hD b hb
  have hb' : b ∈ L.erase a := (List.mem_erase_of_ne hba).2 hb
  have hLT : L.Perm (a :: b :: (L.erase a).erase b) :=
    (List.perm_cons_erase ha).trans (List.Perm.cons a (List.perm_cons_erase hb'))
  have hTlen : ((L.erase a).erase b).length = m - 2 := by
    rw [List.length_erase_of_mem hb', List.length_erase_of_mem ha]
    omega
  generalize hTdef : (L.erase a).erase b = T at hLT hTlen
  have hallT : ∀ w : List ℕ, w.Perm (a :: b :: T) → (Nat.ofDigits 10 w).Prime :=
    fun w hw => hall w (hw.trans hLT.symm)
  have hDT : ∀ x ∈ T, x ∈ DL := fun x hx => hD x (hLT.symm.subset (by simp [hx]))
  by_cases h3 : ∃ c ∈ T, c ≠ a ∧ c ≠ b
  · exfalso
    obtain ⟨c, hc, hca, hcb⟩ := h3
    have hcD := hDT c hc
    have hTU : T.Perm (c :: T.erase c) := List.perm_cons_erase hc
    have hUlen : (T.erase c).length = m - 3 := by
      rw [List.length_erase_of_mem hc]; omega
    have hall3 : ∀ w : List ℕ, w.Perm (a :: b :: c :: T.erase c) → (Nat.ofDigits 10 w).Prime :=
      fun w hw => hallT w (hw.trans ((hTU.cons b).cons a).symm)
    have hDU : ∀ x ∈ T.erase c, x ∈ DL := fun x hx => hDT x (List.mem_of_mem_erase hx)
    generalize T.erase c = U at hall3 hUlen hDU
    rcases U with _ | ⟨x, _ | ⟨y, V⟩⟩
    · simp at hUlen; omega
    · exact kill_comp (comp4 haD hbD hcD (hDU x (by simp)) (Ne.symm hba) hca.symm hcb.symm) hall3
    · exact kill_cov (s := [a, b, c, x, y]) (t := V) rfl
        (cov5 haD hbD hcD (hDU x (by simp)) (hDU y (by simp)) (Ne.symm hba) hca.symm hcb.symm)
        hall3
  push Not at h3
  by_cases haT : a ∈ T
  · by_cases hbT : b ∈ T
    · -- two digits, each at least twice
      exfalso
      have hbT' : b ∈ T.erase a := (List.mem_erase_of_ne hba).2 hbT
      have hTU : T.Perm (a :: b :: (T.erase a).erase b) :=
        (List.perm_cons_erase haT).trans (List.Perm.cons a (List.perm_cons_erase hbT'))
      have hUlen : ((T.erase a).erase b).length = m - 4 := by
        rw [List.length_erase_of_mem hbT', List.length_erase_of_mem haT]; omega
      have hall4 : ∀ w : List ℕ, w.Perm (a :: b :: a :: b :: (T.erase a).erase b) →
          (Nat.ofDigits 10 w).Prime :=
        fun w hw => hallT w (hw.trans ((hTU.cons b).cons a).symm)
      have hDU : ∀ x ∈ (T.erase a).erase b, x ∈ DL :=
        fun x hx => hDT x (List.mem_of_mem_erase (List.mem_of_mem_erase hx))
      generalize (T.erase a).erase b = U at hall4 hUlen hDU
      rcases U with _ | ⟨x, V⟩
      · exact kill_comp (comp4b haD hbD (Ne.symm hba)) hall4
      · exact kill_cov (s := [a, b, a, b, x]) (t := V) rfl
          (cov5b haD hbD (hDU x (by simp)) (Ne.symm hba)) hall4
    · -- b occurs once, every other digit is a
      have hTa : T = List.replicate (m - 2) a := by
        refine List.eq_replicate_iff.2 ⟨hTlen, fun c hc => ?_⟩
        by_contra h
        exact hbT (h3 c hc h ▸ hc)
      have hp : L.Perm (b :: List.replicate (m - 1) a) := by
        refine hLT.trans ?_
        rw [hTa, show m - 1 = (m - 2) + 1 by omega, List.replicate_succ]
        exact List.Perm.swap _ _ _
      exact ⟨nearrep hm4 haD hbD (Ne.symm hba) hp hall, a, b, by simpa [DL] using haD,
        by simpa [DL] using hbD, Ne.symm hba, hp⟩
  · -- a occurs once, every other digit is b
    have hTb : T = List.replicate (m - 2) b := by
      refine List.eq_replicate_iff.2 ⟨hTlen, fun c hc => ?_⟩
      exact h3 c hc (fun h => haT (h ▸ hc))
    have hp : L.Perm (a :: List.replicate (m - 1) b) := by
      refine hLT.trans ?_
      rw [hTb, show m - 1 = (m - 2) + 1 by omega, List.replicate_succ]
    exact ⟨nearrep hm4 hbD haD hba hp hall, b, a, by simpa [DL] using hbD,
      by simpa [DL] using haD, hba, hp⟩
