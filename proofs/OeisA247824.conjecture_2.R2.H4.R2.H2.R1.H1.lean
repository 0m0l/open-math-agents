import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1

-- Step OeisA247824.conjecture_2.R2.H4.R2.H2.R1.H1: hypothesis H1 of reduction OeisA247824.conjecture_2.R2.H4.R2.H2.R1
-- Credit: @tushargupta-hy
-- H1 := (Nat.primeCounting 11092009835083 % 9 = 7)

section
namespace H2Seg
def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))
theorem testBit_periodic {step : ℕ} (hstep : 0 < step) (depth k : ℕ) :
    (periodic step depth).testBit k =
      decide (k < step * 2 ^ depth ∧ k % step = 0) := by
  induction depth generalizing k with
  | zero =>
    simp only [periodic, pow_zero, Nat.mul_one]
    have hone : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [hone]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ depth ih =>
    let span := step * 2 ^ depth
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (depth + 1) = span + span := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    have hl : Nat.lor (periodic step depth) (Nat.shiftLeft (periodic step depth)
        (Nat.mul step (Nat.pow 2 depth))) =
        (periodic step depth) ||| ((periodic step depth) <<< (step * 2 ^ depth)) := rfl
    simp only [periodic]
    rw [hl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih, hdouble]
    change
      (decide (k < span ∧ k % step = 0) ||
        (decide (span ≤ k) && decide (k - span < span ∧ (k - span) % step = 0))) =
        decide (k < span + span ∧ k % step = 0)
    by_cases hk : k < span
    · have hk' : ¬span ≤ k := by omega
      have hk'' : k < span + span := by omega
      simp [hk, hk', hk'']
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, hle, heq, hiff]
def cpat (p depth len : ℕ) : ℕ := Nat.xor (periodic p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem testBit_cpat {p depth len k : ℕ} (hp : 0 < p) (hlen : len ≤ p * 2 ^ depth)
    (hk : k < len) : (cpat p depth len).testBit k = decide (¬ p ∣ k) := by
  have h : cpat p depth len = periodic p depth ^^^ (2 ^ len - 1) := rfl
  rw [h, Nat.testBit_xor, testBit_periodic hp, Nat.testBit_two_pow_sub_one]
  have hk2 : k < p * 2 ^ depth := lt_of_lt_of_le hk hlen
  by_cases hd : p ∣ k
  · simp [hk, hk2, hd, Nat.mod_eq_zero_of_dvd hd]
  · have : k % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [hk, hk2, hd, this]
theorem dvd_odd_iff {p A j : ℕ} (hp : p % 2 = 1) :
    p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) % p := by
  have hp1 : 0 < p := by omega
  have key : 2 * (j + (A + (p + 1) / 2)) = (2 * (A + j) + 1) + p := by omega
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp
  have h1 : p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) := by
    constructor
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := by rw [key]; exact dvd_add h dvd_rfl
      exact hcop.dvd_of_dvd_mul_left this
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := dvd_mul_of_dvd_right h 2
      rw [key] at this
      exact (Nat.dvd_add_right dvd_rfl).mp (by simpa [add_comm] using this)
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.add_mod j ((A + (p + 1) / 2) % p), Nat.mod_mod]
def clr (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpat p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem testBit_clr {A s p depth S j : ℕ} (hp : p % 2 = 1) (hlen : S + p ≤ p * 2 ^ depth)
    (hj : j < S) :
    (clr A s p depth S).testBit j = (s.testBit j && decide (¬ p ∣ 2 * (A + j) + 1)) := by
  have hp1 : 0 < p := by omega
  have hr : (A + (p + 1) / 2) % p < p := Nat.mod_lt _ hp1
  have hc : clr A s p depth S = s &&& (cpat p depth (S + p) >>> ((A + (p + 1) / 2) % p)) := rfl
  rw [hc, Nat.testBit_and, Nat.testBit_shiftRight, testBit_cpat hp1 hlen (by omega)]
  have := (dvd_odd_iff (A := A) (j := j) hp)
  rw [add_comm j] at this
  simp only [this]
def sieveSeg (A S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSeg A S t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))
def ValidPat (S : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, S + e.1 ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth (S + e.1)
theorem testBit_sieveSeg {A S j : ℕ} (hj : j < S) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPat S e) →
    ((sieveSeg A S L s).testBit j = true ↔
      (s.testBit j = true ∧ ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + j) + 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [sieveSeg]
  | cons e t ih =>
    intro s hv
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hstep : Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))
        = clr A s e.1 depth S := by
      rw [hpat]; rfl
    simp only [sieveSeg]
    rw [hstep, ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')),
      testBit_clr hodd hlen hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
end H2Seg
end

section
namespace H2Small
open H2Seg
def ValidC (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth N
def landFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => landFold t (Nat.land s e.2)
theorem testBit_landFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidC N e) →
    ((landFold L s).testBit k = true ↔ (s.testBit k = true ∧ ∀ e ∈ L, ¬ e.1 ∣ k)) := by
  intro L
  induction L with
  | nil => intro s _; simp [landFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [landFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.land s e.2).testBit k = (s.testBit k && (cpat e.1 depth N).testBit k) := by
      rw [hpat]; exact Nat.testBit_and _ _ _
    rw [this, testBit_cpat hp hlen hk]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
def ValidM (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = periodic e.1 depth
def xorFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => xorFold t (Nat.xor s e.2)
theorem testBit_xorFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidM N e) →
    (xorFold L s).testBit k = (s.testBit k ^^ decide ((L.filter (fun e => e.1 ∣ k)).length % 2 = 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [xorFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [xorFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.xor s e.2).testBit k = (s.testBit k ^^ (periodic e.1 depth).testBit k) := by
      rw [hpat]; exact Nat.testBit_xor _ _ _
    rw [this, testBit_periodic hp]
    have hk' : k < e.1 * 2 ^ depth := lt_of_lt_of_le hk hlen
    by_cases hd : e.1 ∣ k
    · have hm : k % e.1 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hk', hm, and_self, decide_true, List.filter_cons, hd, List.length_cons]
      cases s.testBit k <;> cases h : decide ((List.filter (fun e => decide (e.1 ∣ k)) t).length % 2 = 1) <;>
        simp_all <;> omega
    · have hm : k % e.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hm, List.filter_cons, hd]
end H2Small
end

section
open ArithmeticFunction
namespace H2Mu
theorem mu_eq {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    moebius n = (-1) ^ n.primeFactors.card := by
  rw [moebius_apply_of_squarefree hsq,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hsq,
    cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
theorem card_pf_eq {n y : ℕ} {PL : List ℕ} (hnd : PL.Nodup)
    (hPL : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y) (h1 : 1 ≤ n) (hy : n ≤ y) :
    n.primeFactors.card = (PL.filter (fun p => p ∣ n)).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, hPL, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp, le_trans (Nat.le_of_dvd (by omega) hd) hy⟩, hd⟩
  · rintro ⟨⟨hp, _⟩, hd⟩
    exact ⟨hp, hd, by omega⟩
theorem sqfree_iff {n y : ℕ} (h1 : 1 ≤ n) (hy : n ≤ y) :
    Squarefree n ↔ ∀ m, 2 ≤ m → m * m ≤ y → ¬ (m * m) ∣ n := by
  constructor
  · intro hs m hm _ hd
    have := hs m hd
    rw [Nat.isUnit_iff] at this
    omega
  · intro h x hx
    rw [Nat.isUnit_iff]
    by_contra hne
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · interval_cases x
      · simp at hx; omega
      · exact hne rfl
    · exact h x hge (le_trans (Nat.le_of_dvd (by omega) hx) hy) hx
end H2Mu
end

section
namespace H2Enum
noncomputable def enumAcc (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun m off acc => Bool.rec (List.cons off acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d
theorem beq_rec {α : Type} (m : ℕ) (a b : α) :
    Bool.rec (motive := fun _ => α) a b (Nat.beq m 0) = if m = 0 then b else a := by
  by_cases h : m = 0
  · subst h; rfl
  · have hb : Nat.beq m 0 = false := by
      cases h' : Nat.beq m 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [hb, if_neg h]
theorem enumAcc_zero (m off : ℕ) (acc : List ℕ) :
    enumAcc 0 m off acc = if m = 0 then acc else off :: acc := beq_rec m _ _
theorem enumAcc_succ (d m off : ℕ) (acc : List ℕ) :
    enumAcc (d + 1) m off acc = if m = 0 then acc else
      enumAcc d (m % 2 ^ 2 ^ d) off (enumAcc d (m >>> 2 ^ d) (off + 2 ^ d) acc) :=
  beq_rec m _ _
theorem enumAcc_spec : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    ∀ i, i ∈ enumAcc d m off acc ↔ (off ≤ i ∧ m.testBit (i - off) = true) ∨ i ∈ acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm i
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · simp
    · simp only [one_ne_zero, if_false, List.mem_cons]
      constructor
      · rintro (h | h)
        · left; subst h; simp
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · left
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact h.symm
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2; omega
        · right; exact h
  | succ d ih =>
    intro m off acc hm i
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      rw [ih _ _ _ hlo, ih _ _ _ hhi]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      constructor
      · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          left; exact ⟨h1, h2.2⟩
        · left; refine ⟨by have := Nat.zero_le (2 ^ d); omega, ?_⟩
          have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
          rw [this] at h2; exact h2
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · by_cases hlt : i - off < 2 ^ d
          · left; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hlt, h2⟩
          · right; left
            refine ⟨by omega, ?_⟩
            have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
            rw [this]; exact h2
        · right; right; exact h
theorem enumAcc_nodup : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d → acc.Nodup →
    (∀ a ∈ acc, off + 2 ^ d ≤ a) → (enumAcc d m off acc).Nodup ∧
      ∀ a ∈ enumAcc d m off acc, off ≤ a := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hnd hacc
    rw [enumAcc_zero]
    split_ifs
    · exact ⟨hnd, fun a ha => by have := hacc a ha; omega⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun h => by have := hacc off h; simp at this, hnd⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · omega
      · have := hacc a h; omega
  | succ d ih =>
    intro m off acc hm hnd hacc
    rw [enumAcc_succ]
    split_ifs
    · exact ⟨hnd, fun a ha => le_trans (Nat.le_add_right _ _) (hacc a ha)⟩
    · have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨n1, b1⟩ := ih _ (off + 2 ^ d) acc hhi hnd
        (fun a ha => by have := hacc a ha; rw [h2] at this; linarith)
      obtain ⟨n2, b2⟩ := ih _ off _ hlo n1 b1
      exact ⟨n2, fun a ha => b2 a ha⟩
theorem sum_enum {d m off : ℕ} (hm : m < 2 ^ 2 ^ d) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ off ≤ i ∧ m.testBit (i - off) = true)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ s, f i = ((enumAcc d m off []).map f).sum := by
  have hnd := (enumAcc_nodup d m off [] hm List.nodup_nil (by simp)).1
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext i
  rw [List.mem_toFinset, enumAcc_spec d m off [] hm, hs]
  simp
end H2Enum
end

section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
theorem phi_le_two (z k : ℕ) (hk : k ≤ 2) : Φ z k = z := by
  unfold Φ
  rw [filter_true_of_mem]
  · simp
  · intro n _ m hm h2
    omega
theorem phi_succ_of_not_prime {k : ℕ} (hk : ¬ k.Prime) (z : ℕ) : Φ z (k + 1) = Φ z k := by
  unfold Φ
  congr 1
  apply filter_congr
  intro n _
  constructor
  · intro h m hm
    exact h m (by omega)
  · intro h m hm h2 hmn
    rcases (show m < k ∨ m = k by omega) with hlt | heq
    · exact h m hlt h2 hmn
    · subst heq
      have hm1 : m ≠ 1 := by omega
      have hmin := Nat.minFac_prime hm1
      have hlt : m.minFac < m := by
        rcases Nat.lt_or_ge m.minFac m with h1 | h1
        · exact h1
        · exact absurd (Nat.prime_def_minFac.mpr
            ⟨by omega, le_antisymm (Nat.minFac_le (by omega)) h1⟩) hk
      exact h m.minFac hlt hmin.two_le ((Nat.minFac_dvd m).trans hmn)
theorem phi_succ_of_prime {p : ℕ} (hp : p.Prime) (z : ℕ) :
    Φ z (p + 1) + Φ (z / p) p = Φ z p := by
  unfold Φ
  set A := (Icc 1 z).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)
  have hsplit := card_filter_add_card_filter_not (s := A) (fun n => p ∣ n)
  have hA : ((Icc 1 z).filter (fun n => ∀ m < p + 1, 2 ≤ m → ¬ m ∣ n)) =
      A.filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [A, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun m hm => h2 m (by omega)⟩, h2 p (by omega) hp.two_le⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun m hm h2m => ?_⟩
      rcases (show m < p ∨ m = p by omega) with hlt | heq
      · exact h2 m hlt h2m
      · subst heq; exact h3
  have hB : ((Icc 1 (z / p)).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)).card =
      (A.filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm
      simp only [A, mem_filter, mem_Icc] at hm ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      refine ⟨⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_⟩, dvd_mul_right _ _⟩
      · have := Nat.div_mul_le_self z p
        nlinarith [Nat.mul_le_mul_left p h2]
      · intro d hd h2d hdvd
        have hd1 : d ≠ 1 := by omega
        have hq := Nat.minFac_prime hd1
        have hqd : d.minFac ∣ p * m := (Nat.minFac_dvd d).trans hdvd
        have hle := Nat.minFac_le (show 0 < d by omega)
        rcases (Nat.Prime.dvd_mul hq).mp hqd with c | c
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp c
          omega
        · exact h3 d.minFac (by omega) hq.two_le c
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      simp only [A, mem_filter, mem_Icc] at hn
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨m, rfl⟩⟩ := hn
      refine ⟨m, ?_, rfl⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro d hd h2d hdvd
        exact h3 d hd h2d (hdvd.mul_left p)
  rw [hA, hB]
  omega
theorem phi_telescope (z k0 : ℕ) : ∀ K, k0 ≤ K →
    Φ z K + ∑ p ∈ (Ico k0 K).filter Nat.Prime, Φ (z / p) p = Φ z k0 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [← ih]
    have hIco : Ico k0 (K + 1) = insert K (Ico k0 K) := by
      ext n; simp only [mem_Ico, mem_insert]; omega
    have hnot : K ∉ Ico k0 K := by simp
    by_cases hp : K.Prime
    · rw [hIco, filter_insert, if_pos hp, sum_insert (by simp)]
      rw [← phi_succ_of_prime hp z]
      ring
    · rw [hIco, filter_insert, if_neg hp, phi_succ_of_not_prime hp]
theorem phi_easy {z k : ℕ} (hk : 2 ≤ k) (hz : z < k ^ 2) (hkz : k ≤ z + 1) :
    Φ z k + Nat.primeCounting (k - 1) = 1 + Nat.primeCounting z := by
  have hset : (Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n) =
      insert 1 ((Nat.primesLE z) \ (Nat.primesLE (k - 1))) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_insert, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hn : n = 1
      · exact Or.inl hn
      · right
        have hmf := Nat.minFac_prime hn
        have hge : k ≤ n.minFac := by
          by_contra hlt
          exact h3 n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
        have hprime : n.Prime := by
          by_contra hnp
          have := Nat.minFac_sq_le_self (by omega) hnp
          have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
          omega
        refine ⟨⟨h2, hprime⟩, fun h => ?_⟩
        have := Nat.minFac_le (show 0 < n by omega)
        rw [hprime.minFac_eq] at hge
        omega
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h
        refine ⟨⟨le_rfl, by omega⟩, fun m hm h2m hdvd => ?_⟩
        have := Nat.le_of_dvd one_pos hdvd
        omega
      · have hkn : k ≤ n := by
          by_contra hlt
          exact h3 ⟨by omega, h2⟩
        refine ⟨⟨h2.one_lt.le, h1⟩, fun m hm h2m hdvd => ?_⟩
        rcases (Nat.dvd_prime h2).mp hdvd with c | c <;> omega
  have hsub : Nat.primesLE (k - 1) ⊆ Nat.primesLE z := Nat.primesLE_mono (by omega)
  have h1 : (1 : ℕ) ∉ (Nat.primesLE z) \ (Nat.primesLE (k - 1)) := by
    simp [Nat.mem_primesLE, Nat.not_prime_one]
  have hc := card_le_card hsub
  unfold Φ
  rw [hset, card_insert_of_notMem h1, card_sdiff_of_subset hsub]
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc ⊢
  omega
end H2Phi
end

section
open Finset ArithmeticFunction
namespace H2Lmo
open H2Phi
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
theorem mu_prime_mul {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) : moebius (p * m) = - moebius m := by
  rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm),
    moebius_apply_prime hp]
  ring
theorem sum_split {p : ℕ} (hp : p.Prime) (y : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hPp : ¬ P p) (f : ℕ → ℤ) :
    ∑ n ∈ SFP (fun q => P q ∨ q = p) y, f n =
      ∑ n ∈ SFP P y, f n + ∑ m ∈ SFP P (y / p), f (p * m) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdisj : Disjoint (SFP P y) ((SFP P (y / p)).image (p * ·)) := by
    rw [disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn'
    simp only [SFP, mem_filter, mem_Icc] at hn hm
    have hm0 : m ≠ 0 := by omega
    have : p ∈ (p * m).primeFactors := by
      rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors]; simp
    exact hPp (hn.2.2 p this)
  have hinj : Set.InjOn (p * ·) (SFP P (y / p) : Set ℕ) := by
    intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [← sum_image hinj, ← sum_union hdisj]
  congr 1
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_union, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, hsq, hP⟩
    by_cases hpn : p ∣ n
    · right
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := by rintro rfl; simp at h1
      obtain ⟨_, _, hsqm⟩ := Nat.squarefree_mul_iff.mp hsq
      have hcop := (Nat.squarefree_mul_iff.mp hsq).1
      have hpm : ¬ p ∣ m := (Nat.Prime.coprime_iff_not_dvd hp).mp hcop
      refine ⟨m, ⟨⟨by omega, ?_⟩, hsqm, ?_⟩, rfl⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro q hq
        have hq' : q ∈ (p * m).primeFactors := by
          rw [Nat.primeFactors_mul hp0 hm0]; exact mem_union_right _ hq
        rcases hP q hq' with h | h
        · exact h
        · subst h
          exact absurd (Nat.dvd_of_mem_primeFactors hq) hpm
    · left
      refine ⟨⟨h1, h2⟩, hsq, fun q hq => ?_⟩
      rcases hP q hq with h | h
      · exact h
      · subst h; exact absurd (Nat.dvd_of_mem_primeFactors hq) hpn
  · rintro (⟨⟨h1, h2⟩, hsq, hP⟩ | ⟨m, ⟨⟨h1, h2⟩, hsq, hP⟩, rfl⟩)
    · exact ⟨⟨h1, h2⟩, hsq, fun q hq => Or.inl (hP q hq)⟩
    · have hm0 : m ≠ 0 := by omega
      have hpm : ¬ p ∣ m := by
        intro hdvd
        have := hP p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)
        exact hPp this
      refine ⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_, ?_⟩
      · have := Nat.div_mul_le_self y p
        nlinarith [Nat.mul_le_mul_left p h2]
      · exact Nat.squarefree_mul_iff.mpr
          ⟨(Nat.Prime.coprime_iff_not_dvd hp).mpr hpm, hp.prime.squarefree, hsq⟩
      · intro q hq
        rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors] at hq
        rcases mem_union.mp hq with h | h
        · exact Or.inr (mem_singleton.mp h)
        · exact Or.inl (hP q h)
def Ord (k y z : ℕ) : ℤ := ∑ n ∈ SFP (· < k) y, moebius n * ((z / n : ℕ) : ℤ)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
def Spec (k y z : ℕ) : ℤ := ∑ r ∈ (range k).filter Nat.Prime, Inner r k y z
theorem SFP_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ q, q.Prime → (P q ↔ Q q)) (y : ℕ) : SFP P y = SFP Q y := by
  unfold SFP
  apply filter_congr
  intro n _
  constructor
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mp (hP q hq)⟩
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mpr (hP q hq)⟩
theorem SFP_zero (P : ℕ → Prop) [DecidablePred P] : SFP P 0 = ∅ := by
  unfold SFP; simp
theorem SFP_empty_factors (P : ℕ → Prop) [DecidablePred P] (hP : ∀ q, q.Prime → ¬ P q)
    {y : ℕ} (hy : 1 ≤ y) : SFP P y = {1} := by
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨h1, _⟩, _, hq⟩
    by_contra hn
    have hn1 : n ≠ 1 := hn
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_prime_and_dvd hn1
    exact hP q hq1 (hq q (Nat.mem_primeFactors.mpr ⟨hq1, hq2, by omega⟩))
  · rintro rfl
    exact ⟨⟨le_rfl, hy⟩, squarefree_one, by simp⟩
theorem not_dvd_of_mem {P : ℕ → Prop} [DecidablePred P] {p m y : ℕ} (hp : p.Prime)
    (hPp : ¬ P p) (hm : m ∈ SFP P y) : ¬ p ∣ m := by
  intro h
  simp only [SFP, mem_filter, mem_Icc] at hm
  exact hPp (hm.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
theorem ord_step {p : ℕ} (hp : p.Prime) (y z : ℕ) :
    Ord (p + 1) y z = Ord p y z - Ord p (y / p) (z / p) := by
  unfold Ord
  rw [SFP_congr (P := (· < p + 1)) (Q := fun q => q < p ∨ q = p) (fun q _ => by omega) y,
    sum_split hp y (· < p) (lt_irrefl p)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  rw [mu_prime_mul hp (not_dvd_of_mem (P := (· < p)) hp (lt_irrefl p) hm), Nat.mul_comm p m,
    ← Nat.div_div_eq_div_mul z m p, Nat.div_div_eq_div_mul, Nat.mul_comm m p,
    ← Nat.div_div_eq_div_mul]
  ring
theorem inner_step {p r : ℕ} (hp : p.Prime) (hr : r < p) (y z : ℕ) :
    Inner r (p + 1) y z = Inner r p y z - Inner r p (y / p) (z / p) := by
  unfold Inner
  rw [SFP_congr (P := fun q => r < q ∧ q < p + 1) (Q := fun q => (r < q ∧ q < p) ∨ q = p)
      (fun q _ => by omega) y,
    sum_split hp y (fun q => r < q ∧ q < p) (by omega)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  have hpm := not_dvd_of_mem hp (P := fun q => r < q ∧ q < p) (by omega) hm
  have hcond : (y < p * m * r) ↔ (y / p < m * r) := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    constructor <;> intro h <;> linarith [mul_comm p (m * r), mul_assoc p m r]
  have hz : z / (p * m * r) = z / p / (m * r) := by
    rw [Nat.div_div_eq_div_mul, mul_assoc]
  by_cases hc : y / p < m * r
  · rw [if_pos (hcond.mpr hc), if_pos hc, mu_prime_mul hp hpm, hz]; ring
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]; ring
theorem inner_self {p : ℕ} (hp : p.Prime) {y : ℕ} (hy : 1 ≤ y) (z : ℕ) :
    Inner p (p + 1) y z = if y < p then ((Φ (z / p) p : ℕ) : ℤ) else 0 := by
  unfold Inner
  rw [SFP_empty_factors _ (fun q _ => by omega) hy]
  simp
theorem lmo (k : ℕ) : ∀ y, 1 ≤ y → ∀ z, ((Φ z k : ℕ) : ℤ) = Ord k y z - Spec k y z := by
  induction k with
  | zero =>
    intro y hy z
    have h1 : SFP (· < 0) y = {1} := SFP_empty_factors _ (fun q _ => by omega) hy
    unfold Ord Spec
    rw [h1]
    simp [phi_le_two z 0 (by omega)]
  | succ k ih =>
    intro y hy z
    by_cases hk : k.Prime
    · have hstep := phi_succ_of_prime hk z
      have hspec : Spec (k + 1) y z = Spec k y z - Spec k (y / k) (z / k) +
          (if y < k then ((Φ (z / k) k : ℕ) : ℤ) else 0) := by
        unfold Spec
        have hr : (range (k + 1)).filter Nat.Prime = insert k ((range k).filter Nat.Prime) := by
          rw [range_add_one, filter_insert, if_pos hk]
        rw [hr, sum_insert (by simp), inner_self hk hy, ← sum_sub_distrib]
        rw [add_comm]
        congr 1
        apply sum_congr rfl
        intro r hr'
        exact inner_step hk (by simpa using (mem_filter.mp hr').1) y z
      rw [hspec, ord_step hk]
      have hphi : ((Φ z (k + 1) : ℕ) : ℤ) = Φ z k - Φ (z / k) k := by omega
      rw [hphi, ih y hy z]
      by_cases hyk : y < k
      · have h0 : y / k = 0 := Nat.div_eq_of_lt hyk
        have ho : Ord k 0 (z / k) = 0 := by simp [Ord, SFP_zero]
        have hs : Spec k 0 (z / k) = 0 := by simp [Spec, Inner, SFP_zero]
        rw [if_pos hyk, h0, ho, hs]
        ring
      · rw [if_neg hyk, ih (y / k) ((Nat.le_div_iff_mul_le hk.pos).mpr (by omega)) (z / k)]
        ring
    · have hphi := phi_succ_of_not_prime hk z
      have hord : Ord (k + 1) y z = Ord k y z := by
        unfold Ord
        rw [SFP_congr (P := (· < k + 1)) (Q := (· < k))
          (fun q hq => ⟨fun h => by
            rcases (show q < k ∨ q = k by omega) with h | h
            · exact h
            · exact absurd (h ▸ hq) hk, fun h => by omega⟩) y]
      have hspec : Spec (k + 1) y z = Spec k y z := by
        unfold Spec
        rw [range_add_one, filter_insert, if_neg hk]
        apply sum_congr rfl
        intro r _
        unfold Inner
        rw [SFP_congr (P := fun q => r < q ∧ q < k + 1) (Q := fun q => r < q ∧ q < k)
          (fun q hq => ⟨fun h => ⟨h.1, by
            rcases (show q < k ∨ q = k by omega) with h' | h'
            · exact h'
            · exact absurd (h' ▸ hq) hk⟩, fun h => ⟨h.1, by omega⟩⟩) y]
      rw [hphi, hord, hspec, ih y hy z]
end H2Lmo
end

section
open Finset
namespace H2Masks
open H2Seg H2Small H2Mu H2Enum
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
def depthC (N m : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div N m)) 1
def cEntry (N m : ℕ) : ℕ × ℕ := (m, cpat m (depthC N m) N)
def mEntry (N m : ℕ) : ℕ × ℕ := (m, periodic m (depthC N m))
theorem depthC_spec {N m : ℕ} (hm : 0 < m) : N ≤ m * 2 ^ depthC N m := by
  have h1 := @Nat.lt_log2_self (N / m)
  have h2 := Nat.lt_mul_div_succ N hm
  show N ≤ m * 2 ^ (Nat.log2 (N / m) + 1)
  calc N ≤ m * (N / m + 1) := h2.le
    _ ≤ m * 2 ^ (Nat.log2 (N / m) + 1) := Nat.mul_le_mul_left m h1
theorem cEntry_valid {N m : ℕ} (hm : 0 < m) : ValidC N (cEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
theorem mEntry_valid {N m : ℕ} (hm : 0 < m) : ValidM N (mEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
noncomputable def sqPats (N s : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => cEntry N (Nat.mul (Nat.add k 2) (Nat.add k 2)) :: ih) s
theorem mem_sqPats {N s : ℕ} {e : ℕ × ℕ} :
    e ∈ sqPats N s ↔ ∃ m, 2 ≤ m ∧ m < s + 2 ∧ e = cEntry N (m * m) := by
  induction s with
  | zero =>
    show e ∈ ([] : List (ℕ × ℕ)) ↔ _
    simp only [List.not_mem_nil, false_iff]; rintro ⟨m, h1, h2, _⟩; omega
  | succ s ih =>
    show e ∈ cEntry N ((s + 2) * (s + 2)) :: sqPats N s ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨m, h1, h2, h3⟩)
      · exact ⟨s + 2, by omega, by omega, h⟩
      · exact ⟨m, h1, by omega, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      rcases (show m = s + 2 ∨ m < s + 2 by omega) with h | h
      · left; rw [h3, h]
      · right; exact ⟨m, h1, h, h3⟩
noncomputable def sqMask (N s : ℕ) : ℕ := landFold (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
theorem testBit_sqMask {N s n : ℕ} (hn : n < N) (hs : ∀ m, m * m < N → m < s + 2) :
    (sqMask N s).testBit n = true ↔ (1 ≤ n ∧ Squarefree n) := by
  unfold sqMask
  rw [testBit_landFold hn _ _ (fun e he => by
    obtain ⟨m, h1, _, rfl⟩ := mem_sqPats.mp he
    exact cEntry_valid (by nlinarith))]
  have hb : (Nat.sub (Nat.pow 2 N) 2).testBit n = decide (1 ≤ n) := by
    show (2 ^ N - 2).testBit n = _
    have hN : 1 ≤ N := by omega
    have : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
      have : 2 ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hp : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
      omega
    rw [this]
    rcases n with _ | n
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.testBit_two_pow_sub_one]
      simp; omega
  rw [hb, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, (sqfree_iff (y := N - 1) h1 (by omega)).mpr fun m hm hmy hd => ?_⟩
    have := hs m (by omega)
    exact h2 _ (mem_sqPats.mpr ⟨m, hm, this, rfl⟩) hd
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he hd => ?_⟩
    obtain ⟨m, hm1, _, rfl⟩ := mem_sqPats.mp he
    have := (sqfree_iff (y := N - 1) h1 (by omega)).mp h2 m hm1
    exact this (le_trans (Nat.le_of_dvd (by omega) hd) (by omega)) hd
noncomputable def parMask (N : ℕ) (PL : List ℕ) : ℕ := xorFold (lmap (mEntry N) PL) 0
theorem testBit_parMask {N n : ℕ} {PL : List ℕ} (hn : n < N) (hpos : ∀ p ∈ PL, 0 < p) :
    (parMask N PL).testBit n = decide ((PL.filter (fun p => p ∣ n)).length % 2 = 1) := by
  unfold parMask
  rw [testBit_xorFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact mEntry_valid (hpos p hp)), Nat.zero_testBit, Bool.false_xor, lmap_eq]
  congr 3
  rw [List.filter_map, List.length_map]
  rfl
noncomputable def negMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.land (sqMask (Nat.add y 1) s) (parMask (Nat.add y 1) PL)
noncomputable def posMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.xor (sqMask (Nat.add y 1) s) (negMask y s PL)
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
theorem mu_of_bits {y n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hy : n ≤ y)
    (hsq : Squarefree n) :
    ArithmeticFunction.moebius n =
      if (PL.filter (fun p => p ∣ n)).length % 2 = 1 then -1 else 1 := by
  rw [mu_eq (by omega) hsq, card_pf_eq hPL.nodup hPL.mem h1 hy]
  split_ifs with h
  · rw [← Nat.odd_iff] at h; exact h.neg_one_pow
  · have h' : (PL.filter (fun p => p ∣ n)).length % 2 = 0 := by omega
    rw [← Nat.even_iff] at h'; exact h'.neg_one_pow
theorem testBit_negMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (negMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = -1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold negMask
  show (sqMask (y + 1) s &&& parMask (y + 1) PL).testBit n = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_sqMask (by omega) hs,
    testBit_parMask (by omega) hpos, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by rw [mu_of_bits hPL h1 hn h2, if_pos h3]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mu_of_bits hPL h1 hn h2] at h3
    by_contra hc; rw [if_neg hc] at h3; norm_num at h3
theorem testBit_posMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (posMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = 1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold posMask negMask
  show (sqMask (y + 1) s ^^^ (sqMask (y + 1) s &&& parMask (y + 1) PL)).testBit n = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_parMask (by omega) hpos]
  have hsq := testBit_sqMask (N := y + 1) (s := s) (n := n) (by omega) hs
  cases hb : (sqMask (y + 1) s).testBit n
  · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
    rw [hb] at hsq
    rintro ⟨h1, h2, _⟩; exact absurd (hsq.mpr ⟨h1, h2⟩) (by simp)
  · rw [hb] at hsq
    obtain ⟨h1, h2⟩ := hsq.mp rfl
    rw [mu_of_bits hPL h1 hn h2]
    by_cases hc : (PL.filter (fun p => p ∣ n)).length % 2 = 1
    · simp [hc]
    · simp [hc, h1, h2]
theorem landFold_le : ∀ (L : List (ℕ × ℕ)) (s : ℕ), landFold L s ≤ s := by
  intro L
  induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem sqMask_lt (N s : ℕ) : sqMask N s < 2 ^ N := by
  unfold sqMask
  have := landFold_le (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
  have h2 : Nat.sub (Nat.pow 2 N) 2 < 2 ^ N := by
    show 2 ^ N - 2 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem negMask_lt (y s : ℕ) (PL : List ℕ) : negMask y s PL < 2 ^ (y + 1) :=
  lt_of_le_of_lt Nat.and_le_left (sqMask_lt _ _)
theorem posMask_lt (y s : ℕ) (PL : List ℕ) : posMask y s PL < 2 ^ (y + 1) :=
  Nat.xor_lt_two_pow (sqMask_lt _ _) (negMask_lt y s PL)
theorem mask_bit_le {m N n : ℕ} (hm : m < 2 ^ N) (h : m.testBit n = true) : n < N := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h
theorem ord_eq {y s d : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (x : ℕ) :
    H2Lmo.Ord (y + 1) y x =
      ((enumAcc d (posMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum -
      ((enumAcc d (negMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum := by
  have hle : ∀ m, m < 2 ^ (y + 1) → m < 2 ^ 2 ^ d := fun m hm =>
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hd)
  have hset : H2Lmo.SFP (· < y + 1) y = (Icc 1 y).filter Squarefree := by
    unfold H2Lmo.SFP
    apply filter_congr
    intro n hn
    simp only [mem_Icc] at hn
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun q hq => ?_⟩
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      omega
  unfold H2Lmo.Ord
  rw [hset]
  have hsplit : ∀ n ∈ (Icc 1 y).filter Squarefree,
      ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((x / n : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((x / n : ℕ) : ℤ) else 0) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hn.2]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  congr 1
  · apply sum_enum (hle _ (posMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_posMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (posMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_posMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  · apply sum_enum (hle _ (negMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_negMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (negMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_negMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
noncomputable def roughMask (N : ℕ) (L : List ℕ) : ℕ :=
  landFold (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
theorem testBit_roughMask {N n : ℕ} {L : List ℕ} (hn : n < N) (hpos : ∀ p ∈ L, 0 < p) :
    (roughMask N L).testBit n = true ↔ ∀ p ∈ L, ¬ p ∣ n := by
  unfold roughMask
  rw [testBit_landFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact cEntry_valid (hpos p hp))]
  rw [show Nat.sub (Nat.pow 2 N) 1 = 2 ^ N - 1 from rfl, Nat.testBit_two_pow_sub_one, lmap_eq]
  simp [hn, cEntry]
theorem roughMask_lt (N : ℕ) (L : List ℕ) : roughMask N L < 2 ^ N := by
  unfold roughMask
  have := landFold_le (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
  have h2 : Nat.sub (Nat.pow 2 N) 1 < 2 ^ N := by
    show 2 ^ N - 1 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem sum_modEq {M : ℤ} (t : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ i ∈ t, f i ≡ g i [ZMOD M]) :
    ∑ i ∈ t, f i ≡ ∑ i ∈ t, g i [ZMOD M] := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a t)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
noncomputable def leafMask (sgn rough : ℕ) (r y : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land sgn rough) (Nat.add (Nat.div y r) 1)
theorem inner_eq {y s d r x M : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime) (hry : r ≤ y)
    (F : ℕ → ℕ) (hF : ∀ n, y / r < n → n ≤ y → (F n : ℤ) ≡ (H2Phi.Φ (x / (n * r)) r : ℤ) [ZMOD M]) :
    H2Lmo.Inner r (y + 1) y x ≡
      ((enumAcc d (leafMask (posMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum -
      ((enumAcc d (leafMask (negMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum [ZMOD M] := by
  set R := roughMask (y + 1) (PL.filter (· ≤ r)) with hR
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  have hRbit : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
    intro n h1 hn
    rw [hR, testBit_roughMask (by generalize y / r = Q at *; omega) hpos]
    constructor
    · intro h q hq
      by_contra hc
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by generalize y / r = Q at *; omega) hqd) hn
      exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
    · intro h p hp hpd
      obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
      have hpp := ((hPL.mem p).mp hpl).1
      have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by generalize y / r = Q at *; omega⟩)
      simp at hpr; omega
  have hlt : ∀ sg, sg < 2 ^ (y + 1) → leafMask sg R r y < 2 ^ 2 ^ d := by
    intro sg hsg
    unfold leafMask
    show (sg &&& R) >>> (y / r + 1) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_left
      (lt_of_lt_of_le hsg (Nat.pow_le_pow_right (by norm_num) hd)))
  have hbit : ∀ sg n, y / r + 1 ≤ n → ((leafMask sg R r y).testBit (n - (y / r + 1)) =
      (sg.testBit n && R.testBit n)) := by
    intro sg n hn
    unfold leafMask
    show ((sg &&& R) >>> (y / r + 1)).testBit _ = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, show y / r + 1 + (n - (y / r + 1)) = n by generalize y / r = Q at *; omega]
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) ↔
      (y / r + 1 ≤ n ∧ n ≤ y ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    have hdiv : y < n * r ↔ y / r + 1 ≤ n := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr.pos]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨hdiv.mp h5, h2, h3, fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by generalize y / r = Q at *; omega, h2⟩, h3, fun q hq => ⟨h4 q hq, ?_⟩⟩, hdiv.mpr h1⟩
      have := Nat.le_of_dvd (by generalize y / r = Q at *; omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold H2Lmo.Inner
  rw [← sum_filter]
  have hsplit : ∀ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r),
      ArithmeticFunction.moebius n * ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) := by
    intro n hn
    have hsq := ((hmem n).mp hn).2.2.1
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  refine Int.ModEq.sub ?_ ?_
  · rw [← sum_enum (hlt _ (posMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = 1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_posMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (posMask_lt y s PL) h2.1
        rw [testBit_posMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
  · rw [← sum_enum (hlt _ (negMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = -1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_negMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (negMask_lt y s PL) h2.1
        rw [testBit_negMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
end H2Masks
end

section
open Finset
namespace H2Pop
def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card
theorem bitIndices_length_eq {t N : ℕ} (hN : t < 2 ^ N) :
    t.bitIndices.length = cntBits t N := by
  unfold cntBits
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hN
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact Bool.false_ne_true h
  · exact fun h => h.2
theorem modEq_count {g M t N : ℕ} (hg : 2 ^ g ≡ 1 [MOD M])
    (hbits : ∀ i, t.testBit i = true → g ∣ i) (hN : t < 2 ^ N) :
    t ≡ cntBits t N [MOD M] := by
  rw [← bitIndices_length_eq hN]
  conv_lhs => rw [← Nat.sum_map_two_pow_bitIndices t]
  have hall : ∀ i ∈ t.bitIndices, g ∣ i := fun i hi => hbits i (Nat.mem_bitIndices.mp hi)
  generalize t.bitIndices = L at hall ⊢
  induction L with
  | nil => simp; rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨c, hc⟩ := hall a (by simp)
    have h1 : 2 ^ a ≡ 1 [MOD M] := by
      rw [hc, pow_mul]
      simpa using hg.pow c
    have h2 := ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))
    rw [add_comm L.length 1]
    exact h1.add h2
def classPart (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (H2Seg.periodic g W) r)) r
theorem testBit_classPart {s g W r i : ℕ} (hg : 0 < g) :
    (classPart s g W r).testBit i =
      (s.testBit (i + r) && decide (i < g * 2 ^ W ∧ i % g = 0)) := by
  have h : classPart s g W r = (s &&& (H2Seg.periodic g W <<< r)) >>> r := rfl
  rw [h, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    H2Seg.testBit_periodic hg]
  simp [show r ≤ i + r by omega]
  rw [add_comm r i]
theorem cnt_classPart {s g W r : ℕ} (hg : 0 < g) (hr : r < g) :
    cntBits (classPart s g W r) (g * 2 ^ W) =
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = r)).card := by
  unfold cntBits
  apply card_bij (fun i _ => i + r)
  · intro i hi
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    obtain ⟨_, h1, h2, h3⟩ := hi
    have hdiv : g ∣ g * 2 ^ W := dvd_mul_right _ _
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
    obtain ⟨d, hd⟩ := hdiv
    refine ⟨?_, h1, ?_⟩
    · have : c < d := by
        by_contra hcd
        have : g * d ≤ g * c := Nat.mul_le_mul_left g (by omega)
        omega
      have : g * c + g ≤ g * d := by nlinarith
      omega
    · rw [hc, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have hkr : r ≤ k := by
      have := Nat.mod_le k g; omega
    refine ⟨k - r, ?_, by omega⟩
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq, Nat.sub_add_cancel hkr]
    refine ⟨by omega, h2, by omega, ?_⟩
    have := Nat.div_add_mod k g
    have : k - r = g * (k / g) := by omega
    rw [this, Nat.mul_mod_right]
def classSum (s g W : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSum s g W r) (classPart s g W r)
theorem classSum_modEq {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    ∀ n, n ≤ g → classSum s g W n ≡
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card [MOD M] := by
  intro n
  induction n with
  | zero => intro _; simp [classSum]; rfl
  | succ n ih =>
    intro hn
    have hbits : ∀ i, (classPart s g W n).testBit i = true → g ∣ i := by
      intro i hi
      rw [testBit_classPart hg] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact Nat.dvd_of_mod_eq_zero hi.2.2
    have hlt : classPart s g W n < 2 ^ (g * 2 ^ W) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [testBit_classPart hg]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hpart := (modEq_count hgM hbits hlt)
    rw [cnt_classPart hg (by omega)] at hpart
    have hsplit : ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n + 1)).card =
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card +
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = n)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_filter, mem_union]
        by_cases hb : s.testBit k = true <;> simp [hb] <;> omega
      · rw [disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit]
    exact (ih (by omega)).add hpart
theorem classSum_count {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    classSum s g W g ≡ cntBits s (g * 2 ^ W) [MOD M] := by
  have := classSum_modEq (s := s) (W := W) hg hgM g le_rfl
  unfold cntBits
  convert this using 2
  ext k; simp only [mem_filter]
  constructor
  · intro h; exact ⟨h.1, h.2, Nat.mod_lt _ hg⟩
  · intro h; exact ⟨h.1, h.2.1⟩
end H2Pop
end

section
open Finset
namespace H2Count
open H2Phi H2Seg H2Pop
def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance
def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)
theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (hn : n % 2 = 1)
    (hL : Complete k L) : (∀ e ∈ L, ¬ e.1 ∣ n) ↔ Surv k n := by
  constructor
  · intro h m hm h2 hdvd
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hdvd
    by_cases h2q : m.minFac = 2
    · rw [h2q] at hqn; omega
    · have h3 : 3 ≤ m.minFac := by have := hq.two_le; omega
      obtain ⟨e, he, hep⟩ := hL.2 _ hq h3 (by omega)
      exact h e he (hep ▸ hqn)
  · intro h e he hdvd
    exact h e.1 (hL.1 e he).2 (by have := (hL.1 e he).1; omega) hdvd
theorem phi_odd {z k : ℕ} (hk : 3 ≤ k) :
    Φ z k = ((range ((z + 1) / 2)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold Φ
  symm
  apply card_bij (fun i _ => 2 * i + 1)
  · intro i hi
    simp only [mem_filter, mem_range, mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro a _ b _ h; omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hodd : n % 2 = 1 := by
      by_contra hc
      exact h3 2 (by omega) le_rfl (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨n / 2, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have : 2 * (n / 2) + 1 = n := by omega
    rw [this]; exact h3
theorem seg_count {A S t k : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (ht : t ≤ S)
    (hv : ∀ e ∈ L, ValidPat S e) (hL : Complete k L) (N : ℕ) (hN : S ≤ N) :
    cntBits (sieveSeg A S L (2 ^ S - 1) % 2 ^ t) N =
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold cntBits
  apply card_bij (fun j _ => A + j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hj ⊢
    obtain ⟨_, hjt, hbit⟩ := hj
    have hjS : j < S := by omega
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one] at hbit
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := (surv_iff hk (by omega) hL).mp hbit.2
    simpa using this
  · intro a _ b _ h; omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨i - A, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    have hjS : i - A < S := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have : A + (i - A) = i := by omega
    rw [this]
    exact (surv_iff hk (by omega) hL).mpr h3
end H2Count
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count
namespace H2Demo
def depthOf (S p : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div (Nat.add S p) p)) 1
def oddPats (S k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter (fun m => Nat.ble 3 m && Nat.beq (Nat.mod m 2) 1)).map
    (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
theorem mem_oddPats {S k : ℕ} {e : ℕ × ℕ} (he : e ∈ oddPats S k) :
    ∃ p, p < k ∧ 3 ≤ p ∧ p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold oddPats at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hpk, hb⟩ := List.mem_filter.mp hp
  rw [Bool.and_eq_true] at hb
  exact ⟨p, List.mem_range.mp hpk, Nat.le_of_ble_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2, rfl⟩
theorem oddPats_valid (S k : ℕ) : ∀ e ∈ oddPats S k, ValidPat S e := by
  intro e he
  obtain ⟨p, _, h3, hodd, rfl⟩ := mem_oddPats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem oddPats_complete {S k : ℕ} : Complete k (oddPats S k) := by
  constructor
  · intro e he
    obtain ⟨p, hk, h3, _, rfl⟩ := mem_oddPats he
    exact ⟨h3, hk⟩
  · intro p hp h3 hk
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold oddPats
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h3, Nat.beq_eq.mpr hodd⟩
end H2Demo
end

section
namespace H2Bits
noncomputable def bitsDesc (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih b => Bool.rec (Nat.log2 b :: ih (Nat.sub b (Nat.pow 2 (Nat.log2 b)))) []
      (Nat.beq b 0)) fuel
private theorem split_top {b : ℕ} (hb : b ≠ 0) :
    b = 2 ^ b.log2 + (b - 2 ^ b.log2) ∧ b - 2 ^ b.log2 < 2 ^ b.log2 := by
  have h1 := Nat.log2_self_le hb
  have h2 := @Nat.lt_log2_self b
  rw [pow_succ] at h2
  omega
theorem bitsDesc_spec : ∀ (fuel b : ℕ), b < 2 ^ fuel →
    (∀ i, i ∈ bitsDesc fuel b ↔ b.testBit i = true) ∧
    (bitsDesc fuel b).Pairwise (· > ·) ∧ (∀ i ∈ bitsDesc fuel b, i < fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hb
    have : b = 0 := by simpa using hb
    subst this
    simp [bitsDesc]
  | succ fuel ih =>
    intro b hb
    by_cases h0 : b = 0
    · subst h0
      simp [bitsDesc]
    · have hbeq : Nat.beq b 0 = false := by
        cases h : Nat.beq b 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h0
      have hdef : bitsDesc (fuel + 1) b = b.log2 :: bitsDesc fuel (b - 2 ^ b.log2) := by
        simp only [bitsDesc, hbeq]; rfl
      obtain ⟨hsplit, hrest⟩ := split_top h0
      have hk : b.log2 < fuel + 1 := (Nat.log2_lt h0).mpr hb
      have hrest' : b - 2 ^ b.log2 < 2 ^ fuel :=
        lt_of_lt_of_le hrest (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨hm, hp, hlt⟩ := ih _ hrest'
      rw [hdef]
      set k := b.log2
      set r := b - 2 ^ k
      have hbits : ∀ i, b.testBit i = (if i = k then true else if i < k then r.testBit i else false) := by
        intro i
        rw [hsplit]
        split_ifs with h1 h2
        · subst h1
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hrest]; rfl
        · exact Nat.testBit_two_pow_add_gt h2 r
        · have : k < i := by omega
          apply Nat.testBit_eq_false_of_lt
          calc 2 ^ k + r < 2 ^ k + 2 ^ k := by omega
            _ = 2 ^ (k + 1) := by ring
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) this
      have hr_lt : ∀ i, r.testBit i = true → i < k := by
        intro i hi
        by_contra hc
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrest
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        exact Bool.false_ne_true hi
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [List.mem_cons, hm, hbits]
        constructor
        · rintro (h | h)
          · simp [h]
          · have := hr_lt i h
            simp [show i ≠ k by omega, this, h]
        · intro h
          split_ifs at h with h1 h2
          · exact Or.inl h1
          · exact Or.inr h
      · rw [List.pairwise_cons]
        exact ⟨fun i hi => hr_lt i ((hm i).mp hi), hp⟩
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · omega
        · have := hlt i h; omega
end H2Bits
end

section
open Finset
namespace H2Glue
open H2Phi H2Seg H2Pop H2Count H2Demo H2Bits
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lsum] at ih ⊢; rw [List.map_cons, List.sum_cons, ← ih]; rfl
def oddTab (S k : ℕ) : ℕ := sieveSeg 0 S (oddPats S k) (Nat.sub (Nat.pow 2 S) 1)
theorem surv_prime {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < k ^ 2) :
    Surv k n ↔ n.Prime := by
  constructor
  · intro h
    have hn1 : n ≠ 1 := by omega
    have hmf := Nat.minFac_prime hn1
    have hge : k ≤ n.minFac := by
      by_contra hlt
      exact h n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  · intro hp m hm h2 hd
    rcases (Nat.dvd_prime hp).mp hd with c | c <;> omega
noncomputable def primesIn (S k a b : ℕ) : List ℕ :=
  (bitsDesc (Nat.sub (Nat.div b 2) (Nat.div a 2))
      (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
        (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2))))).map
    (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
theorem mem_primesIn {S k a b : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (p : ℕ) :
    p ∈ primesIn S k a b ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  have hlt : (oddTab S k >>> lo) % 2 ^ len < 2 ^ len := Nat.mod_lt _ (by positivity)
  obtain ⟨hm, _, _⟩ := bitsDesc_spec len _ hlt
  unfold primesIn
  show p ∈ (bitsDesc len ((oddTab S k >>> lo) % 2 ^ len)).map (fun j => 2 * (lo + j) + 1) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hjl, hbit⟩ := hj
    have hjS : lo + j < S := by omega
    unfold oddTab at hbit
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one] at hbit
    rw [zero_add] at hbit
    have hsurv := (surv_iff hk (by omega) oddPats_complete).mp hbit.2
    have h1 : a ≤ 2 * (lo + j) + 1 := by omega
    have h2 : 2 * (lo + j) + 1 < b := by omega
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hsurv, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hjS : lo + (p / 2 - lo) < S := by omega
    unfold oddTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have heq : 2 * (0 + (lo + (p / 2 - lo))) + 1 = p := by omega
    rw [heq]
    exact (surv_iff hk hodd oddPats_complete).mpr
      ((surv_prime (by omega) (by omega) (by omega)).mpr hp)
end H2Glue
end

section
open Finset
namespace H2Primes
open H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
noncomputable def lmapN (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l
theorem lmapN_eq (f : ℕ → ℕ) (l : List ℕ) : lmapN f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmapN] at ih ⊢; rw [List.map_cons, ← ih]
noncomputable def primesE (S k a b d : ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesE_spec {S k a b d : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesE S k a b d).Nodup ∧ ∀ p, p ∈ primesE S k a b d ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := (oddTab S k >>> lo) % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesE S k a b d = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesE; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), ?_⟩
  intro p
  have hmem := mem_primesIn hk hka hb hS p
  unfold primesIn at hmem
  rw [List.mem_map] at hmem ⊢
  rw [← hmem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mpr hj
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mp hj
theorem range_append {l1 l2 : List ℕ} {a b c : ℕ}
    (h1 : l1.Nodup ∧ ∀ p, p ∈ l1 ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h2 : l2.Nodup ∧ ∀ p, p ∈ l2 ↔ p.Prime ∧ b ≤ p ∧ p < c) (hab : a ≤ b) (hbc : b ≤ c) :
    (l1 ++ l2).Nodup ∧ ∀ p, p ∈ l1 ++ l2 ↔ p.Prime ∧ a ≤ p ∧ p < c := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    have := ((h1.2 p).mp hp).2.2; have := ((h2.2 q).mp hq).2.1; omega
  · intro p
    rw [List.mem_append, h1.2, h2.2]
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) <;> exact ⟨h, by omega, by omega⟩
    · rintro ⟨h, h3, h4⟩
      by_cases hpb : p < b
      · exact Or.inl ⟨h, h3, hpb⟩
      · exact Or.inr ⟨h, by omega, h4⟩
theorem small_primes (b : ℕ) (l : List ℕ) (hb : b ≤ 64)
    (h : ∀ p < 64, (p ∈ l ↔ (Nat.Prime p ∧ 2 ≤ p ∧ p < b))) (hl : ∀ p ∈ l, p < 64)
    (hnd : l.Nodup) :
    l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < b := by
  refine ⟨hnd, fun p => ?_⟩
  by_cases hp : p < 64
  · exact h p hp
  · constructor
    · intro hm; exact absurd (hl p hm) hp
    · rintro ⟨_, _, h3⟩; omega
theorem toPrimeList {y : ℕ} {l : List ℕ}
    (h : l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < y + 1) : PrimeList y l :=
  ⟨h.1, fun p => by rw [h.2]; constructor
                    · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega⟩
                    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.two_le, by omega⟩⟩
end H2Primes
end

section
open Finset
namespace H2SegT
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
noncomputable def primePats (S : ℕ) (PL : List ℕ) : List (ℕ × ℕ) :=
  lmap (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
    (PL.filter (fun p => Nat.beq (Nat.mod p 2) 1))
theorem mem_primePats {S : ℕ} {PL : List ℕ} {e : ℕ × ℕ} (he : e ∈ primePats S PL) :
    ∃ p ∈ PL, p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold primePats at he
  rw [lmap_eq] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
  exact ⟨p, h1, Nat.eq_of_beq_eq_true h2, rfl⟩
theorem primePats_valid {S : ℕ} {PL : List ℕ} : ∀ e ∈ primePats S PL, ValidPat S e := by
  intro e he
  obtain ⟨p, _, hodd, rfl⟩ := mem_primePats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem primePats_complete {S k : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k) :
    Complete k (primePats S PL) := by
  constructor
  · intro e he
    obtain ⟨p, hp, hodd, rfl⟩ := mem_primePats he
    have := (hPL.mem p).mp hp
    have h2 := this.1.two_le
    exact ⟨by omega, by omega⟩
  · intro p hp h3 hk'
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold primePats; rw [lmap_eq]
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp, by omega⟩, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    exact Nat.beq_eq.mpr hodd
noncomputable def segTab (A S : ℕ) (PL : List ℕ) : ℕ :=
  sieveSeg A S (primePats S PL) (Nat.sub (Nat.pow 2 S) 1)
def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem Fc_seg {A S t k W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc k (A + t) ≡ Fc k A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg A S (primePats S PL) (2 ^ S - 1) % 2 ^ t)
    (W := W) hg hgM
  rw [hc] at hcs
  have hsplit : Fc k (A + t) = Fc k A +
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit]
  exact Nat.ModEq.add_left _ hcs.symm
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = Fc k ((z + 1) / 2) := phi_odd hk
theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2
theorem surv_eq_of_prime_range {k Y m : ℕ} (hk : 2 ≤ k) (hkY : k ≤ Y) (hYm : Y ≤ m) (hm : m < k ^ 2) :
    Surv k m ↔ Surv Y m := by
  constructor
  · intro h
    have hp := (H2Glue.surv_prime hk (by omega) hm).mp h
    intro d hd h2 hdd
    rcases (Nat.dvd_prime hp).mp hdd with c | c <;> omega
  · exact surv_mono hkY
theorem Fc_seg_lo {A S t k Y W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hkY : k ≤ Y) (hA : Y ≤ 2 * A + 1) (hend : 2 * (A + S) < k ^ 2)
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc Y (A + t) ≡ Fc Y A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg A S (primePats S PL) (2 ^ S - 1) % 2 ^ t)
    (W := W) hg hgM
  rw [hc] at hcs
  have hsame : ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))) =
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))) := by
    apply filter_congr
    intro i hi
    simp only [mem_Ico] at hi
    exact surv_eq_of_prime_range (by omega) hkY (by omega) (by nlinarith)
  rw [hsame] at hcs
  have hsplit : Fc Y (A + t) = Fc Y A +
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit]
  exact Nat.ModEq.add_left _ hcs.symm
theorem Fc_seg_gen {A S t k Y W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hcase : k = Y ∨ (k ≤ Y ∧ Y ≤ 2 * A + 1 ∧ 2 * (A + S) < k ^ 2))
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc Y (A + t) ≡ Fc Y A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  rcases hcase with rfl | ⟨h1, h2, h3⟩
  · exact Fc_seg hPL hk ht hW hg hgM
  · exact Fc_seg_lo hPL hk h1 h2 h3 ht hW hg hgM
end H2SegT
end

section
open H2Glue H2Enum H2Masks H2Primes
namespace H2TargetOrd
noncomputable def primes (y : ℕ) : List ℕ :=
  [2,3,5,7,11,13] ++ primesE 128 14 14 177 7 ++ primesE 16384 177 177 (y+1) 14
theorem primes_ok {y : ℕ} (ha : 177 ≤ y + 1) (hb : y ≤ 31110) : PrimeList y (primes y) := by
  apply toPrimeList
  refine range_append (range_append (small_primes 14 _ (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num; omega) (by omega) (by norm_num; omega)) (by norm_num) ha
theorem lsum_cast (f : ℕ → ℕ) (l : List ℕ) :
    ((lsum f l : ℕ) : ℤ) = (l.map (fun a => (f a : ℤ))).sum := by
  rw [lsum_eq]
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]
set_option maxRecDepth 100000 in
def pos1 : lsum (fun n => 11092009835083 / n)
    (enumAcc 15 (posMask 22301 148 (primes 22301)) 0 []) = 39543967354768 := by decide +kernel
set_option maxRecDepth 100000 in
def neg1 : lsum (fun n => 11092009835083 / n)
    (enumAcc 15 (negMask 22301 148 (primes 22301)) 0 []) = 39550167198089 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ord1 : H2Lmo.Ord (22301+1) 22301 11092009835083 = (-6199843321 : ℤ) := by
  rw [ord_eq (primes_ok (y := 22301) (by decide) (by decide)) (s := 148) (d := 15)
    (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos1, neg1]
  decide
end H2TargetOrd
end

section
open Finset H2Count H2Seg H2Pop H2Phi H2SegT H2Masks H2Glue H2Enum H2Demo
namespace H2Middle
def Matches (T A S r : ℕ) : Prop :=
  ∀ j < S, T.testBit j = true ↔ Surv r (2*(A+j)+1)
theorem clear_spec {T A S p : ℕ} (ht : Matches T A S p) (hp : p.Prime) (h3 : 3 ≤ p) :
    Matches (clr A T p (depthOf S p) S) A S (p+1) := by
  intro j hj
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hlen : S+p ≤ p*2^(depthOf S p) :=
    (Nat.lt_mul_div_succ (S+p) hp.pos).le.trans
      (Nat.mul_le_mul_left p (@Nat.lt_log2_self ((S+p)/p)))
  rw [testBit_clr hodd hlen hj, Bool.and_eq_true, decide_eq_true_eq, ht j hj]
  constructor
  · rintro ⟨h,hp'⟩ m hm h2
    by_cases he : m = p
    · simpa [he] using hp'
    · exact h m (by omega) h2
  · intro h
    exact ⟨fun m hm => h m (by omega), h p (by omega) (by omega)⟩
theorem skip_spec {T A S a b : ℕ} (ht : Matches T A S a) (ha : 2 ≤ a)
    (hab : a ≤ b) (hgap : ∀ p, a ≤ p → p < b → ¬p.Prime) : Matches T A S b := by
  intro j hj
  rw [ht j hj]
  constructor
  · intro h m hm h2 hd
    have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < m by omega)
    have hlt : m.minFac < a := by
      by_contra! hma
      exact hgap _ hma (by omega) hpr
    exact h _ hlt hpr.two_le ((Nat.minFac_dvd m).trans hd)
  · exact surv_mono hab
theorem initial (A S : ℕ) : Matches (2^S-1) A S 3 := by
  intro j hj
  rw [Nat.testBit_two_pow_sub_one]
  simp only [hj, decide_true, true_iff]
  intro m hm h2 hd
  have : m = 2 := by omega
  subst m
  omega
def clip (A S t : ℕ) := min S (t-A)
def chunk (T g W u : ℕ) := classSum (Nat.mod T (Nat.pow 2 u)) g W g
theorem chunk_spec {T A S r g W M u : ℕ} (ht : Matches T A S r) (hu : u ≤ S)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    Fc r (A+u) ≡ Fc r A + chunk T g W u [MOD M] := by
  have h := classSum_count (s := T % 2^u) (W := W) hg hm
  have he : cntBits (T % 2^u) (g*2^W) =
      ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    apply congrArg Finset.card
    ext j
    simp only [cntBits, mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hj : j < u
    · rw [ht j (by omega)]
      simp [hj, show j < g*2^W by omega]
    · simp [hj]
  rw [he] at h
  have hc : Fc r (A+u) = Fc r A +
      ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    simp only [Fc, card_filter, sum_range_add]
  rw [hc]
  exact h.symm.add_left _
theorem chunk_clip {T A S r g W M : ℕ} (ht : Matches T A S r)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) (t : ℕ) :
    Fc r (min t (A+S)) ≡ Fc r (min t A) + chunk T g W (clip A S t) [MOD M] := by
  by_cases h : t < A
  · have hz : chunk T g W 0 ≡ 0 [MOD M] := by
      have h0 := chunk_spec ht (Nat.zero_le S) hS hg hm
      simp only [Nat.add_zero] at h0
      exact Nat.ModEq.add_left_cancel' (Fc r A) (by simpa using h0.symm)
    rw [min_eq_left (by omega), min_eq_left h.le, show clip A S t = 0 by simp [clip, Nat.sub_eq_zero_of_le h.le]]
    simpa using hz.symm.add_left (Fc r t)
  · rw [min_eq_right (by omega : A ≤ t), show min t (A+S) = A+clip A S t by unfold clip; omega]
    exact chunk_spec ht (min_le_left ..) hS hg hm
end H2Middle
end

section
open Finset
namespace H2PrefixProduct
def pack (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, f i * B^i
def rep (B n : ℕ) : ℕ := ∑ i ∈ range n, B^i
def pre (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range (i+1), f j
theorem pack_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B f (n+1) = f 0 + B * pack B (fun i => f (i+1)) n := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  simp only [mul_left_comm, mul_comm, mul_assoc, add_comm]
theorem pre_head (f : ℕ → ℕ) (i : ℕ) :
    pre f (i+1) = f 0 + pre (fun j => f (j+1)) i := by
  unfold pre
  rw [sum_range_succ']
  exact add_comm _ _
theorem pack_prefix_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B (pre f) (n+1) =
      f 0 * rep B (n+1) + B * pack B (pre (fun j => f (j+1))) n := by
  rw [pack_head]
  simp only [pre_head, pack, add_mul, sum_add_distrib, ← mul_sum, rep]
  rw [sum_range_succ' (f := fun i => B^i)]
  simp only [pow_succ, ← sum_mul, pow_zero, pre, Nat.zero_add, sum_range_one]
  ring
theorem prefix_product (B : ℕ) (n : ℕ) (f : ℕ → ℕ) :
    pack B f n * rep B n ≡ pack B (pre f) n [MOD B^n] := by
  induction n generalizing f with
  | zero => simp [pack, rep, Nat.ModEq]
  | succ n ih =>
    rw [pack_prefix_head, pack_head, add_mul]
    apply Nat.ModEq.add_left
    rw [mul_assoc]
    have h := (ih (fun i => f (i+1))).mul_left' B
    rw [← pow_succ'] at h
    apply Nat.ModEq.trans _ h
    rw [rep, sum_range_succ, mul_add, mul_add]
    apply Nat.ModEq.symm
    rw [show B * (pack B (fun i => f (i+1)) n * B^n) =
        pack B (fun i => f (i+1)) n * B^(n+1) by ring]
    simp [Nat.ModEq, rep]
theorem pack_digits (B t n : ℕ) :
    pack B (fun i => t / B^i % B) n = t % B^n := by
  induction n with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, ih, pow_succ, Nat.mod_mul]
    ac_rfl
theorem field_of_pack {B n : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B)
    (i : ℕ) (hi : i < n) : pack B f n / B^i % B = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_head]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih _ (fun j hj => hf (j+1) (by omega)) i (by omega)
theorem rep_eq {B : ℕ} (hB : 1 < B) (n : ℕ) : rep B n = (B^n-1)/(B-1) := by
  unfold rep
  rw [← geom_sum_mul_of_one_le hB.le n, Nat.mul_div_cancel _ (by omega)]
theorem prefix_field {B t n i : ℕ} (hB : 1 < B) (hi : i < n)
    (f : ℕ → ℕ) (hd : ∀ j < n, t / B^j % B = f j) (hb : ∀ j < n, pre f j < B) :
    (t * ((B^n-1)/(B-1))) / B^i % B = pre f i := by
  have he : pack B f n = t % B^n := by
    rw [← pack_digits]
    apply sum_congr rfl
    intro j hj
    exact congrArg (fun a => a * B^j) (hd j (mem_range.mp hj)).symm
  have ht : t ≡ pack B f n [MOD B^n] := he ▸ (Nat.mod_modEq _ _).symm
  have h := ((ht.mul_right (rep B n)).trans (prefix_product B n f)).of_dvd
    (pow_dvd_pow B (show i+1 ≤ n by omega))
  unfold Nat.ModEq at h
  rw [pow_succ] at h
  rw [← rep_eq hB, ← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self,
    field_of_pack (by omega) _ hb i hi]
end H2PrefixProduct
end

section
open Finset
namespace H2SegG
open H2Seg H2Pop H2Count
def sieveSegG (A S g : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSegG A S g t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mul g (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))))
def ValidPatG (S g : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, g * (S + e.1) ≤ (g * e.1) * 2 ^ depth ∧
    e.2 = cpat (g * e.1) depth (g * (S + e.1))
theorem testBit_sieveSegG {A S g : ℕ} (hg : 0 < g) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPatG S g e) → ∀ i, i < g * S →
    ((sieveSegG A S g L s).testBit i = true ↔
      (s.testBit i = true ∧ (g ∣ i → ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + i / g) + 1))) := by
  intro L
  induction L with
  | nil => intro s _ i _; simp [sieveSegG]
  | cons e t ih =>
    intro s hv i hi
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hp : 0 < e.1 := by omega
    set r := (A + (e.1 + 1) / 2) % e.1 with hr
    have hrp : r < e.1 := Nat.mod_lt _ hp
    simp only [sieveSegG]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')) i hi]
    have hstep : (Nat.land s (Nat.shiftRight e.2 (Nat.mul g
        (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))).testBit i =
        (s.testBit i && (cpat (g * e.1) depth (g * (S + e.1))).testBit (g * r + i)) := by
      rw [hpat]
      show (s &&& (_ >>> (g * r))).testBit i = _
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hlt : g * r + i < g * (S + e.1) := by nlinarith
    rw [hstep, testBit_cpat (by positivity) hlen hlt]
    have key : g ∣ i → (g * e.1 ∣ g * r + i ↔ e.1 ∣ 2 * (A + i / g) + 1) := by
      intro hgi
      obtain ⟨j, rfl⟩ := hgi
      rw [Nat.mul_div_cancel_left j hg, ← Nat.mul_add, Nat.mul_dvd_mul_iff_left hg,
        dvd_odd_iff hodd, add_comm j r]
    have hnot : ¬ g ∣ i → ¬ (g * e.1 ∣ g * r + i) := by
      intro hgi h
      exact hgi ((Nat.dvd_add_right (dvd_mul_right g r)).mp (dvd_trans (dvd_mul_right g e.1) h))
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    by_cases hgi : g ∣ i
    · rw [key hgi]; tauto
    · have := hnot hgi; tauto
theorem testBit_full {g d i : ℕ} (hg : 0 < g) :
    (periodic g d).testBit i = true ↔ (i < g * 2 ^ d ∧ g ∣ i) := by
  rw [testBit_periodic hg]
  simp [Nat.dvd_iff_mod_eq_zero]
end H2SegG
end

section
open Finset H2Seg H2SegT H2Count H2SegG H2PrefixProduct H2Masks H2Demo
namespace H2PackedRank
def entry (S g p : ℕ) : ℕ × ℕ :=
  (p, cpat (Nat.mul g p) (depthOf S p) (Nat.mul g (Nat.add S p)))
noncomputable def pats (S g : ℕ) (PL : List ℕ) :=
  lmap (entry S g) (PL.filter fun p => Nat.beq (Nat.mod p 2) 1)
theorem valid {S g : ℕ} {PL : List ℕ} : ∀ e ∈ pats S g PL, ValidPatG S g e := by
  intro e he
  unfold pats at he
  rw [lmap_eq] at he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨_,h⟩ := List.mem_filter.mp hp
  have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true h
  refine ⟨ho,depthOf S p,?_,rfl⟩
  have hp : 0 < p := by omega
  have ha := Nat.lt_mul_div_succ (S+p) hp
  have hb := @Nat.lt_log2_self ((S+p)/p)
  change g*(S+p) ≤ g*p*2^(Nat.log2 ((S+p)/p)+1)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left g (ha.le.trans (Nat.mul_le_mul_left p hb))
theorem complete {S g k : ℕ} {PL : List ℕ} (hp : PrimeList (k-1) PL) (hk : 3 ≤ k) :
    Complete k (pats S g PL) := by
  unfold pats
  rw [lmap_eq]
  constructor
  · intro e he
    obtain ⟨p,hpMem,rfl⟩ := List.mem_map.mp he
    obtain ⟨h,hodd⟩ := List.mem_filter.mp hpMem
    obtain ⟨hpr,hlt⟩ := (hp.mem p).mp h
    have := hpr.two_le
    have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true hodd
    change 3 ≤ p ∧ p < k
    omega
  · intro p hpr h3 hlt
    refine ⟨entry S g p, List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨(hp.mem p).mpr ⟨hpr,by omega⟩,?_⟩,rfl⟩,rfl⟩
    exact Nat.beq_eq.mpr (hpr.eq_two_or_odd.resolve_left (by omega))
noncomputable def tab (A d g : ℕ) (PL : List ℕ) :=
  sieveSegG A (Nat.pow 2 d) g (pats (Nat.pow 2 d) g PL) (periodic g d)
private theorem bit_one {b : ℕ} (hb : b ≠ 0) : (1 : ℕ).testBit b = false :=
  Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hb)
theorem field {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hg : 0 < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    tab A d g PL / (2^g)^j % 2^g = if Surv k (2*(A+j)+1) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < g
  · simp only [hb, decide_true, Bool.true_and]
    have hlim : g*j+b < g*2^d := by
      calc
        g*j+b < g*(j+1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left g hj
    have he := testBit_sieveSegG (A := A) hg (pats (2^d) g PL) (periodic g d)
      valid (g*j+b) hlim
    rw [testBit_full hg] at he
    by_cases h0 : b = 0
    · subst b
      simp only [Nat.add_zero, dvd_mul_right, Nat.mul_div_cancel_left _ hg,
        true_implies, true_and, hlim] at he
      rw [surv_iff hk (by omega) (complete hPL hk)] at he
      have hjg := Nat.mul_lt_mul_of_pos_left hj hg
      simp only [hjg, and_self, true_and] at he
      by_cases hs : Surv k (2*(A+j)+1)
      · simpa [hs, tab] using he.mpr hs
      · simpa [hs, tab] using Bool.eq_false_iff.mpr (fun h => hs (he.mp h))
    · have hnd : ¬g ∣ g*j+b := by
        rw [Nat.dvd_add_right (dvd_mul_right g j)]
        exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hb
      have hfalse := Bool.eq_false_iff.mpr (fun h => hnd (he.mp h).1.2)
      simpa [tab, bit_one h0, hfalse] using
        (show false = (if Surv k (2*(A+j)+1) then 1 else 0 : ℕ).testBit b by
          split <;> simp [bit_one h0])
  · have hb0 : b ≠ 0 := by omega
    simp only [hb, decide_false, Bool.false_and]
    split <;> simp [bit_one hb0]
noncomputable def packed (A d g : ℕ) (PL : List ℕ) : ℕ :=
  Nat.mul (tab A d g PL)
    (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul g (Nat.pow 2 d))) 1) (Nat.sub (Nat.pow 2 g) 1))
def atField (v g j : ℕ) := Nat.mod (Nat.shiftRight v (Nat.mul g j)) (Nat.pow 2 g)
theorem count_prefix {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hd : d < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    Fc k (A+(j+1)) = Fc k A + atField (packed A d g PL) g j := by
  let f := fun i => if Surv k (2*(A+i)+1) then 1 else 0
  have hb : ∀ i < 2^d, pre f i < 2^g := by
    intro i hi
    have hle : pre f i ≤ ∑ _a ∈ range (i+1), 1 := by
      apply sum_le_sum
      intro a _
      dsimp [f]
      split <;> decide
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at hle
    exact lt_of_le_of_lt (hle.trans hi) (Nat.pow_lt_pow_right (by decide) hd)
  have hf := prefix_field (t := tab A d g PL) (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : g ≠ 0))
    hj f (fun _ hj => field hk (by omega) hPL hj) hb
  have hev : atField (packed A d g PL) g j = pre f j := by
    change ((tab A d g PL * ((2^(g*2^d)-1)/(2^g-1))) >>> (g*j)) % 2^g = _
    rw [Nat.shiftRight_eq_div_pow]
    simpa only [← pow_mul] using hf
  rw [hev]
  unfold Fc pre
  simp only [card_filter]
  rw [sum_range_add]
end H2PackedRank
end

section
open Finset H2Lmo H2Phi ArithmeticFunction
namespace H2PrimeLevels
theorem cofactors {r y : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2) :
    SFP (fun q => r < q ∧ q < y+1) y = insert 1 ((Ioc r y).filter Nat.Prime) := by
  classical
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_insert, mem_Ioc]
  constructor
  · rintro ⟨⟨hn, hny⟩, _, hf⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    have hm := Nat.minFac_prime h1
    have hmin := (hf _ (Nat.mem_primeFactors.mpr ⟨hm, n.minFac_dvd, by omega⟩)).1
    have hp : n.Prime := by
      by_contra h
      have hsq := Nat.minFac_sq_le_self hn h
      nlinarith [Nat.mul_self_lt_mul_self hmin]
    exact Or.inr ⟨⟨by simpa [hp.minFac_eq] using hmin, hny⟩, hp⟩
  · rintro (rfl | ⟨⟨hrn, hny⟩, hp⟩)
    · simp [show 1 ≤ y by omega]
    · refine ⟨⟨by omega,hny⟩, hp.squarefree, ?_⟩
      intro q hq
      have hqp : q = n := by simpa [hp.primeFactors] using hq
      omega
theorem inner_primes {r y : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2) (x : ℕ) :
    Inner r (y+1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime, (Φ (x/(p*r)) r : ℤ) := by
  classical
  unfold H2Lmo.Inner
  rw [cofactors hr hy hsmall, sum_insert (by simp [show ¬r < 1 by omega])]
  simp only [one_mul, if_neg (not_lt.mpr hy), zero_add, ← sum_neg_distrib]
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hrp, _⟩, hprime⟩ := hp
  rw [if_pos (by nlinarith), moebius_apply_prime hprime]
  ring
theorem inner_easy {r y x : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2)
    (hx : y^3 ≤ x) (hfour : x ≤ r^4) :
    Inner r (y+1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime,
      (1 + (Nat.primeCounting (x/(p*r)) : ℤ) - Nat.primeCounting (r-1)) := by
  rw [inner_primes hr hy hsmall]
  congr 1
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hrp, hpy⟩, _⟩ := hp
  have hd : 0 < p*r := Nat.mul_pos (by omega) (by omega)
  have hlow : r ≤ x/(p*r) := (Nat.le_div_iff_mul_le hd).mpr (le_trans
    (show r*(p*r) ≤ y^3 by rw [show y^3 = y*(y*y) by ring]; gcongr) hx)
  have hhigh : x/(p*r) < r^2 := Nat.div_lt_of_lt_mul (lt_of_le_of_lt hfour
    (show r^4 < p*r*r^2 by
      rw [show r^4 = r*r*r^2 by ring]
      gcongr))
  have h := phi_easy hr hhigh (by omega : r ≤ x/(p*r)+1)
  have hi := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at hi
  linarith
end H2PrimeLevels
end

section
open Finset
namespace H2Query
open H2Pop
theorem cnt_split {T o t C N1 N2 N3 : ℕ} (hot : o ≤ t) (htC : t ≤ o + C) (h1 : t ≤ N1) (h2 : o ≤ N2)
    (h3 : t - o ≤ N3) :
    cntBits (T % 2 ^ t) N1 = cntBits (T % 2 ^ o) N2 + cntBits ((T >>> o) % 2 ^ C % 2 ^ (t - o)) N3 := by
  unfold cntBits
  have e1 : ((range N1).filter (fun i => (T % 2 ^ t).testBit i)) =
      ((range N1).filter (fun i => i < o ∧ T.testBit i)) ∪
        ((range N1).filter (fun i => o ≤ i ∧ i < t ∧ T.testBit i)) := by
    ext i; simp only [mem_filter, mem_union, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hi, h, hb⟩; by_cases hio : i < o
      · exact Or.inl ⟨hi, hio, hb⟩
      · exact Or.inr ⟨hi, by omega, h, hb⟩
    · rintro (⟨hi, hio, hb⟩ | ⟨hi, _, hit, hb⟩)
      · exact ⟨hi, by omega, hb⟩
      · exact ⟨hi, hit, hb⟩
  have hd : Disjoint ((range N1).filter (fun i => i < o ∧ T.testBit i))
      ((range N1).filter (fun i => o ≤ i ∧ i < t ∧ T.testBit i)) := by
    rw [disjoint_filter]; intro i _ h1 h2; omega
  rw [e1, card_union_of_disjoint hd]
  congr 1
  · congr 1; ext i
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hio, hb⟩; exact ⟨by omega, hio, hb⟩
    · rintro ⟨_, hio, hb⟩; exact ⟨by omega, hio, hb⟩
  · apply card_bij (fun i _ => i - o)
    · intro i hi
      simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_shiftRight] at hi ⊢
      obtain ⟨_, hoi, hit, hb⟩ := hi
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [show o + (i - o) = i by omega]; exact hb
    · intro a ha b hb h
      simp only [mem_filter] at ha hb; omega
    · intro j hj
      simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_shiftRight] at hj
      obtain ⟨_, hjt, hjC, hb⟩ := hj
      refine ⟨o + j, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      exact ⟨by omega, by omega, by omega, hb⟩
end H2Query
namespace H2Query
open H2Pop
def mkC (T g W w C o : ℕ) : ℕ × ℕ × ℕ :=
  (o, classSum (Nat.mod T (Nat.pow 2 o)) g W g, Nat.mod (Nat.shiftRight T o) (Nat.pow 2 C))
noncomputable def chunksD (T g W w C o0 : ℕ) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
    (fun k ih => mkC T g W w C (Nat.add o0 (Nat.mul k C)) :: ih) n
noncomputable def walkD (T g W w C : ℕ) (fuel : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → ℕ :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ × ℕ) → List ℕ → ℕ)
    (fun _ qs => List.rec (motive := fun _ => ℕ) 0
      (fun t _ ih => Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) ih) qs)
    (fun _ ih cs qs => List.rec (motive := fun _ => ℕ) 0
      (fun t qs' _ => List.rec (motive := fun _ => ℕ)
        (Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) (ih cs qs'))
        (fun e cs' _ => Bool.rec (ih cs' qs)
          (Bool.rec (Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) (ih cs qs'))
            (Nat.add (Nat.add e.2.1 (classSum (Nat.mod e.2.2 (Nat.pow 2 (Nat.sub t e.1))) g w g)) (ih cs qs'))
            (Nat.blt t (Nat.add e.1 C)))
          (Nat.ble e.1 t)) cs) qs) fuel
end H2Query
end

section
open Finset
namespace H2P2
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
noncomputable def primesSeg (S k a b d : ℕ) (PL : List ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (segTab (Nat.div a 2) S PL)
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesSeg_spec {S k a b d : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL)
    (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2) (hS : b / 2 - a / 2 ≤ S)
    (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesSeg S k a b d PL).Nodup ∧
      ∀ p, p ∈ primesSeg S k a b d PL ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := segTab lo S PL % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesSeg S k a b d PL = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesSeg; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), fun p => ?_⟩
  rw [List.mem_map]
  have hbit : ∀ j, j < len → (m.testBit j = true ↔ Surv k (2 * (lo + j) + 1)) := by
    intro j hj
    rw [hm, Nat.testBit_mod_two_pow]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hj, true_and]
    unfold segTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg (by omega) _ _ primePats_valid, Nat.testBit_two_pow_sub_one]
    simp only [show j < S by omega, decide_true, true_and]
    exact surv_iff hk (by omega) (primePats_complete hPL hk)
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hjl : j < len := by
      by_contra hc
      rw [hm, Nat.testBit_mod_two_pow] at hj; simp at hj; omega
    have hs := (hbit j hjl).mp hj
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hs, by omega, by omega⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    rw [hbit _ (by omega), show 2 * (lo + (p / 2 - lo)) + 1 = p by omega]
    exact (surv_prime (by omega) (by omega) (by omega)).mpr hp
theorem lt_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : (x / p + 1) / 2 < c ↔ x / (2 * c - 1) < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  constructor
  · intro h; have : x / p < 2 * c - 1 := by omega
    rw [Nat.div_lt_iff_lt_mul hp] at this
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm p (2 * c - 1)])
  · intro h
    have : x < p * (2 * c - 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp h
    have : x / p < 2 * c - 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith [mul_comm p (2 * c - 1)])
    omega
theorem le_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : c ≤ (x / p + 1) / 2 ↔ p ≤ x / (2 * c - 1) := by
  have := lt_seg (x := x) hp hc
  constructor
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mpr hc') (by omega)
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mp hc') (by omega)
theorem p2_terms {x k A S W g M kt : ℕ} {PL : List ℕ} (hPL : PrimeList (kt - 1) PL) (hk : 3 ≤ k)
    (hkt : 3 ≤ kt) (hcase : kt = k ∨ (kt ≤ k ∧ k ≤ 2 * A + 1 ∧ 2 * (A + S) < kt ^ 2))
    (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) (lp : List ℕ)
    (hlp : ∀ p ∈ lp, A ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < A + S ∧ x / p < k ^ 2 ∧ k ≤ x / p + 1) :
    (lp.map (fun p => ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ))).sum ≡
      (lp.length : ℤ) * ((Fc k A : ℤ) + (Nat.primeCounting (k - 1) : ℤ)) +
        (lp.map (fun p => ((classSum (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) g W g : ℕ) : ℤ))).sum
        [ZMOD M] := by
  induction lp with
  | nil => simp
  | cons p t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hlp p (by simp)
    have iht := ih (fun q hq => hlp q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have he := phi_easy (z := x / p) (k := k) (by omega) h3 h4
    have hf := Fc_seg_gen (A := A) (S := S) (t := (x / p + 1) / 2 - A) (Y := k) (W := W) (g := g)
      (M := M) hPL hkt hcase (by omega) hW hg hgM
    rw [show A + ((x / p + 1) / 2 - A) = (x / p + 1) / 2 by omega, ← phi_Fc hk] at hf
    have hf' := (Int.natCast_modEq_iff).mpr hf
    have hterm : ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡
        ((Fc k A : ℤ) + (Nat.primeCounting (k - 1) : ℤ)) +
          ((classSum (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) g W g : ℕ) : ℤ) [ZMOD M] := by
      have := congrArg (fun n : ℕ => (n : ℤ)) he
      push_cast at this hf' ⊢
      rw [← this]
      have := hf'.add_right ((Nat.primeCounting (k - 1) : ℤ))
      refine this.trans ?_
      unfold Int.ModEq; ring_nf
    refine (hterm.add iht).trans ?_
    unfold Int.ModEq; push_cast; ring_nf
def pLo (x Y S s : ℕ) : ℕ := max Y (x / (2 * ((s + 1) * S) - 1) + 1)
def pHi (x K S s : ℕ) : ℕ := if s = 0 then K else min K (x / (2 * (s * S) - 1) + 1)
theorem mem_seg_iff {x Y K S s p : ℕ} (hS : 1 ≤ S) (hp : 0 < p) :
    (Y ≤ p ∧ p < K ∧ ((x / p + 1) / 2) / S = s) ↔ (pLo x Y S s ≤ p ∧ p < pHi x K S s) := by
  have hdiv : ((x / p + 1) / 2) / S = s ↔ s * S ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < (s + 1) * S := by
    constructor
    · intro h; subst h
      exact ⟨Nat.div_mul_le_self _ _, by
        have := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
        nlinarith⟩
    · rintro ⟨h1, h2⟩; exact Nat.div_eq_of_lt_le h1 h2
  rw [hdiv]
  have hc1 : 1 ≤ (s + 1) * S := by nlinarith
  rw [lt_seg (x := x) hp hc1]
  unfold pLo pHi
  by_cases hs : s = 0
  · subst hs; simp only [zero_mul, zero_le, true_and, if_true, ge_iff_le]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨max_le h1 (by omega), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨le_of_max_le_left h1, h2, by have := le_of_max_le_right h1; omega⟩
  · rw [if_neg hs, le_seg (x := x) hp (by nlinarith [Nat.pos_of_ne_zero hs])]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨max_le h1 (by omega), lt_min h2 (by omega)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_max_le_left h1, lt_of_lt_of_le h2 (min_le_left _ _),
        by have := le_of_max_le_right h1; omega,
        by have := lt_of_lt_of_le h2 (min_le_right _ _); omega⟩
noncomputable def p2list (x Y K S kp s : ℕ) (PLp : List ℕ) : ℕ → List ℕ := fun _ =>
  let a := pLo x Y S s
  let b := pHi x K S s
  let len := Nat.sub (Nat.div b 2) (Nat.div a 2)
  let dp := Nat.add (Nat.log2 len) 1
  primesSeg (Nat.pow 2 dp) kp a b dp PLp
noncomputable def p2step (x Y K S W g M kp c : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (classSum T g W g)) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
      (lsum (fun p => classSum (Nat.mod T (Nat.pow 2 (Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)))) g W g) ps)) M)
def P2set (Y K : ℕ) : Finset ℕ := (Ico Y K).filter Nat.Prime
def Q (x Y K S M : ℕ) (s : ℕ) (v : ℕ × ℕ) : Prop :=
  (Fc Y (s * S) : ℤ) ≡ v.1 [ZMOD M] ∧
  ∑ p ∈ (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s),
      ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡ v.2 [ZMOD M]
theorem Q_zero (x Y K S M : ℕ) : Q x Y K S M 0 (0, 0) := by
  constructor
  · simp [Fc]
  · simp
theorem sieveSeg_le (A S : ℕ) : ∀ (L : List (ℕ × ℕ)) (s : ℕ), sieveSeg A S L s ≤ s := by
  intro L; induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem segTab_lt (A S : ℕ) (PL : List ℕ) : segTab A S PL < 2 ^ S := by
  unfold segTab
  have := sieveSeg_le A S (primePats S PL) (Nat.sub (Nat.pow 2 S) 1)
  have h : Nat.sub (Nat.pow 2 S) 1 < 2 ^ S := by
    show 2 ^ S - 1 < 2 ^ S
    have : 0 < 2 ^ S := by positivity
    omega
  omega
theorem lsum_cast' (f : ℕ → ℕ) (l : List ℕ) :
    ((lsum f l : ℕ) : ℤ) = (l.map (fun a => (f a : ℤ))).sum := by
  rw [lsum_eq]; induction l with
  | nil => simp
  | cons a t ih => simp [ih]
theorem lsum_one (l : List ℕ) : lsum (fun _ => 1) l = l.length := by
  rw [lsum_eq]; induction l with
  | nil => rfl
  | cons a t ih => simp [ih]; ring
theorem p2_step {x Y K S W g M kp c : ℕ} {PLt PLp : List ℕ} {kt : ℕ}
    (hPLt : PrimeList (kt - 1) PLt) (hkt : 3 ≤ kt) (hY : 3 ≤ Y) (hS1 : 1 ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g)
    (hgM : 2 ^ g ≡ 1 [MOD M]) (hPLp : PrimeList (kp - 1) PLp) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y)
    (hKk : K ≤ kp ^ 2) (hc : (c : ℤ) ≡ (Nat.primeCounting (Y - 1) : ℤ) [ZMOD M])
    (hx : x < Y ^ 3) (hKx : (K - 1) ^ 2 ≤ x)
    {s : ℕ} {v v' : ℕ × ℕ} (hQ : Q x Y K S M s v)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2 * (s * S) + 1 ∧ 2 * (s * S + S) < kt ^ 2))
    (hstep : p2step x Y K S W g M kp c PLt PLp v s = v') : Q x Y K S M (s + 1) v' := by
  obtain ⟨hb, ha⟩ := hQ
  subst hstep
  set T := segTab (s * S) S PLt with hT
  set ps := p2list x Y K S kp s PLp 0 with hps
  have hlen : (pHi x K S s) / 2 - (pLo x Y S s) / 2 ≤ 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) :=
    le_of_lt Nat.lt_log2_self
  have hpLo : Y ≤ pLo x Y S s := le_max_left _ _
  have hpHi : pHi x K S s ≤ K := by unfold pHi; split_ifs <;> simp
  have hspec := primesSeg_spec (S := 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1))
    (d := Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) hPLp hkp (by omega)
    (le_trans hpHi hKk) hlen hlen
  have hpsdef : ps = primesSeg (2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1)) kp
      (pLo x Y S s) (pHi x K S s) (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) PLp := rfl
  rw [← hpsdef] at hspec
  have hfib : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) = ps.toFinset := by
    ext p
    simp only [P2set, mem_filter, mem_Ico, List.mem_toFinset, hspec.2]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mp ⟨h1, h2, h4⟩
      exact ⟨h3, this⟩
    · rintro ⟨h3, h1, h2⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mpr ⟨h1, h2⟩
      exact ⟨⟨⟨this.1, this.2.1⟩, h3⟩, this.2.2⟩
  have hterms := p2_terms (x := x) (A := s * S) (S := S) (W := W) (g := g) (M := M) hPLt hY hkt hcase hW hg hgM ps
    (by
      intro p hp
      obtain ⟨hpr, h1, h2⟩ := (hspec.2 p).mp hp
      have hseg := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 hpr.pos).mpr ⟨h1, h2⟩
      obtain ⟨hYp, hpK, hidx⟩ := hseg
      have hd1 := Nat.div_mul_le_self ((x / p + 1) / 2) S
      have hd2 := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
      rw [hidx] at hd1 hd2
      have hpp : p * p ≤ x := by
        have : p ≤ K - 1 := by omega
        nlinarith [Nat.pow_le_pow_left this 2]
      have hxp : p ≤ x / p := (Nat.le_div_iff_mul_le hpr.pos).mpr hpp
      refine ⟨by nlinarith, by nlinarith, ?_, by omega⟩
      have : x / p * p ≤ x := Nat.div_mul_le_self x p
      have hY3 : Y ^ 3 ≤ p * Y ^ 2 := by nlinarith [Nat.mul_le_mul_right (Y ^ 2) hYp]
      by_contra hc'; push Not at hc'
      nlinarith [Nat.mul_le_mul_right p hc'])
  have hsplit : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s + 1) =
      (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s) ∪
        (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) := by
    ext p; simp only [mem_filter, mem_union]
    by_cases h : p ∈ P2set Y K <;> simp [h]; omega
  have hdisj : Disjoint ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s))
      ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s)) := by
    rw [disjoint_filter]; intro p _ h1 h2; omega
  constructor
  · -- base
    have hf := Fc_seg_gen (A := s * S) (S := S) (t := S) (Y := Y) (W := W) (g := g) (M := M) hPLt hkt
      hcase le_rfl hW hg hgM
    rw [Nat.mod_eq_of_lt (segTab_lt _ _ _), show s * S + S = (s + 1) * S by ring] at hf
    have hf' := (Int.natCast_modEq_iff).mpr hf
    show (Fc Y ((s + 1) * S) : ℤ) ≡ ((Nat.mod (Nat.add v.1 (classSum T g W g)) M : ℕ) : ℤ) [ZMOD M]
    refine hf'.trans ?_
    have : ((Nat.mod (Nat.add v.1 (classSum T g W g)) M : ℕ) : ℤ) ≡ (v.1 : ℤ) + classSum T g W g
        [ZMOD M] := by
      show (((v.1 + classSum T g W g) % M : ℕ) : ℤ) ≡ _ [ZMOD M]
      rw [Int.natCast_mod]; push_cast; exact Int.mod_modEq _ _
    push_cast
    exact (hb.add_right _).trans this.symm
  · rw [hsplit, sum_union hdisj, hfib, List.sum_toFinset _ hspec.1]
    show _ ≡ (((v.2 + lsum (fun _ => 1) ps * (v.1 + c) +
      lsum (fun p => classSum (T % 2 ^ ((x / p + 1) / 2 - s * S)) g W g) ps) % M : ℕ) : ℤ) [ZMOD M]
    rw [Int.natCast_mod]
    refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
    rw [lsum_one]
    push_cast
    rw [lsum_cast']
    refine (ha.add hterms).trans ?_
    have := ((hb.add hc.symm).mul_left (ps.length : ℤ))
    have key := (this.add_right ((ps.map (fun p => ((classSum (segTab (s * S) S PLt %
      2 ^ ((x / p + 1) / 2 - s * S)) g W g : ℕ) : ℤ))).sum)).add_left (v.2 : ℤ)
    refine key.trans ?_
    rw [hT]
    unfold Int.ModEq; ring_nf
theorem p2_final {x Y K S M NS : ℕ} {v : ℕ × ℕ} (hQ : Q x Y K S M NS v)
    (hall : ∀ p ∈ P2set Y K, ((x / p + 1) / 2) / S < NS) :
    ∑ p ∈ P2set Y K, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡ v.2 [ZMOD M] := by
  have := hQ.2
  rwa [filter_true_of_mem hall] at this
theorem lsum_modEq {M : ℕ} (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ a ∈ l, f a ≡ g a [MOD M]) :
    lsum f l ≡ lsum g l [MOD M] := by
  rw [lsum_eq, lsum_eq]
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
noncomputable def p2stepW (x Y K S W g M kp c C nC w : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (classSum T g W g)) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
      (H2Query.walkD T g W w C 1000000 (H2Query.chunksD T g W w C 0 nC)
        (lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps))) M)
end H2P2
end

section
open Finset
namespace H2EasyI
open H2Enum H2Glue H2P2 H2SegT H2PackedRank
theorem list_sum_modEq {M : ℕ} (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ a ∈ l, f a ≡ g a [MOD M]) :
    (l.map f).sum ≡ (l.map g).sum [MOD M] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
noncomputable def pbits (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.lor (Nat.pow 2 p) ih) L
theorem testBit_pbits (L : List ℕ) (i : ℕ) : (pbits L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [pbits]
  | cons a t ih =>
    show (2 ^ a ||| pbits t).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons]
    simp [eq_comm]
noncomputable def ival (B a b dd : ℕ) : List ℕ :=
  enumAcc dd (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) a []
theorem ival_spec {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) :
    (ival B a b dd).Nodup ∧ ∀ i, i ∈ ival B a b dd ↔ a ≤ i ∧ i < b ∧ B.testBit i = true := by
  have hlt : (B >>> a) % 2 ^ (b - a) < 2 ^ 2 ^ dd :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) h)
  refine ⟨(enumAcc_nodup dd _ a [] hlt List.nodup_nil (by simp)).1, fun i => ?_⟩
  show i ∈ enumAcc dd ((B >>> a) % 2 ^ (b - a)) a [] ↔ _
  rw [enumAcc_spec dd _ a [] hlt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega] at h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega]⟩
theorem sum_ival {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ a ≤ i ∧ i < b ∧ B.testBit i = true) (f : ℕ → ℕ) :
    ∑ i ∈ s, f i = lsum f (ival B a b dd) := by
  obtain ⟨hnd, hm⟩ := ival_spec (B := B) h
  rw [lsum_eq, ← List.sum_toFinset f hnd]
  congr 1; ext i; rw [List.mem_toFinset, hm, hs]
def tt (x r p : ℕ) : ℕ := (x / r / p + 1) / 2
theorem seg_iff {x r p D j : ℕ} (hp : 0 < p) (hD : 0 < D) :
    (1 ≤ tt x r p ∧ (tt x r p - 1) / D = j) ↔
      (x / r / (2 * ((j + 1) * D) + 1) < p ∧ p ≤ x / r / (2 * (j * D) + 1)) := by
  unfold tt
  have e1 := lt_seg (x := x / r) (c := (j + 1) * D + 1) hp (by omega)
  have e2 := le_seg (x := x / r) (c := j * D + 1) hp (by omega)
  rw [show 2 * ((j + 1) * D + 1) - 1 = 2 * ((j + 1) * D) + 1 by ring_nf; omega] at e1
  rw [show 2 * (j * D + 1) - 1 = 2 * (j * D) + 1 by ring_nf; omega] at e2
  rw [← e1, ← e2]
  set t := (x / r / p + 1) / 2
  constructor
  · rintro ⟨h1, h2⟩
    have a := Nat.div_mul_le_self (t - 1) D
    have b := Nat.lt_mul_div_succ (t - 1) hD
    rw [h2] at a b
    have m1 : D * (j + 1) = j * D + D := by ring
    have m2 : (j + 1) * D = j * D + D := by ring
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have m2 : (j + 1) * D = j * D + D := by ring
    refine ⟨by omega, Nat.div_eq_of_lt_le ?_ ?_⟩ <;> omega
def Sset (Re y : ℕ) : Finset ℕ := (Icc Re y).filter Nat.Prime
def Pset (r y : ℕ) : Finset ℕ := (Ioc r y).filter Nat.Prime
def segOf (D x r p : ℕ) : ℕ := (tt x r p - 1) / D
def QI (x y Re ke D M j : ℕ) (v : ℕ × ℕ) : Prop :=
  Fc ke (j * D) ≡ v.1 [MOD M] ∧
  ∑ r ∈ Sset Re y, ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j), Fc ke (tt x r p) ≡ v.2 [MOD M]
theorem QI_zero (x y Re ke D M : ℕ) : QI x y Re ke D M 0 (0, 0) := by
  constructor
  · simp [Fc]; rfl
  · simp; rfl
noncomputable def ivalA (B a b : ℕ) : List ℕ := ival B a b (Nat.add (Nat.log2 (Nat.sub b a)) 1)
theorem ivalA_spec {B a b : ℕ} :
    (ivalA B a b).Nodup ∧ ∀ i, i ∈ ivalA B a b ↔ a ≤ i ∧ i < b ∧ B.testBit i = true :=
  ival_spec (le_of_lt Nat.lt_log2_self)
noncomputable def innerL (x y D dd PB j r : ℕ) : List ℕ :=
  ivalA PB (max (r + 1) (x / r / (2 * ((j + 1) * D) + 1) + 1)) (min (y + 1) (x / r / (2 * (j * D) + 1) + 1))
theorem innerL_spec {x y D dd PB j r : ℕ} (hdd : y + 1 ≤ 2 ^ dd) :
    (innerL x y D dd PB j r).Nodup ∧ ∀ p, p ∈ innerL x y D dd PB j r ↔
      max (r + 1) (x / r / (2 * ((j + 1) * D) + 1) + 1) ≤ p ∧
      p < min (y + 1) (x / r / (2 * (j * D) + 1) + 1) ∧ PB.testBit p = true := by
  unfold innerL
  exact ivalA_spec
noncomputable def stepI (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let T := packed (j * 2 ^ d) d g PLe
  let PB := pbits PLy
  ((v.1 + atField T g (2 ^ d - 1)) % M,
   (v.2 + lsum (fun r => lsum (fun p => v.1 + atField T g (tt x r p - j * 2 ^ d - 1))
      (innerL x y (2 ^ d) dd PB j r)) (ival PB ra (rb + 1) dd)) % M)
theorem stepI_spec {x y Re ke d g M dd ra rb j : ℕ} {PLe PLy : List ℕ} {v v' : ℕ × ℕ}
    (hPLy : H2Masks.PrimeList y PLy) (hPLe : H2Masks.PrimeList (ke - 1) PLe) (hke : 3 ≤ ke)
    (hdg : d < g) (hdd : y + 1 ≤ 2 ^ dd) (hRe : Re ≤ ra) (hrb : rb ≤ y) (hy2 : y * y ≤ x)
    (hlo : ∀ r ∈ Sset Re y, r < ra → y ≤ x / r / (2 * ((j + 1) * 2 ^ d) + 1))
    (hhi : ∀ r ∈ Sset Re y, rb < r → x / r / (2 * (j * 2 ^ d) + 1) ≤ r)
    (hQ : QI x y Re ke (2 ^ d) M j v) (h : stepI x y d g M dd ra rb PLe PLy v j = v') :
    QI x y Re ke (2 ^ d) M (j + 1) v' := by
  subst h
  obtain ⟨hb, ha⟩ := hQ
  set D := 2 ^ d with hD
  have hD0 : 0 < D := by positivity
  set T := packed (j * D) d g PLe with hT
  set PB := pbits PLy with hPB
  have hPBb : ∀ i, PB.testBit i = true ↔ i.Prime ∧ i ≤ y := by
    intro i; rw [hPB, testBit_pbits, hPLy.mem]
  have hcp : ∀ r p, 0 < r → 0 < p → 1 ≤ tt x r p → (tt x r p - 1) / D = j →
      Fc ke (tt x r p) ≡ v.1 + atField T g (tt x r p - j * D - 1) [MOD M] := by
    intro r p _ _ h1 h2
    have a := Nat.div_mul_le_self (tt x r p - 1) D
    have b := Nat.lt_mul_div_succ (tt x r p - 1) hD0
    rw [h2] at a b
    have hm : D * (j + 1) = j * D + D := by ring
    have hc := count_prefix (A := j * D) (d := d) (g := g) (k := ke) hke hdg hPLe
      (j := tt x r p - j * D - 1) (by omega)
    rw [show j * D + (tt x r p - j * D - 1 + 1) = tt x r p by omega] at hc
    rw [hc]
    exact Nat.ModEq.add_right _ hb
  constructor
  · -- base
    have hc := count_prefix (A := j * D) (d := d) (g := g) (k := ke) hke hdg hPLe (j := D - 1) (by omega)
    rw [show j * D + (D - 1 + 1) = (j + 1) * D by rw [Nat.sub_add_cancel hD0]; ring] at hc
    show Fc ke ((j + 1) * D) ≡ (v.1 + atField T g (D - 1)) % M [MOD M]
    rw [hc]
    exact (Nat.ModEq.add_right _ hb).trans (Nat.mod_modEq _ _).symm
  · -- partial sums
    show _ ≡ (v.2 + _) % M [MOD M]
    refine Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm
    have hsplit : ∀ r ∈ Sset Re y, ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j + 1), Fc ke (tt x r p) =
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j), Fc ke (tt x r p) +
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p = j), Fc ke (tt x r p) := by
      intro r _
      rw [← sum_union]
      · congr 1; ext p; simp only [mem_filter, mem_union]
        by_cases hp : p ∈ Pset r y <;> simp [hp]; omega
      · rw [disjoint_filter]; intro p _ h1 h2; omega
    rw [sum_congr rfl hsplit, sum_add_distrib]
    refine Nat.ModEq.add ha ?_
    have hrs : (Sset Re y).filter (fun r => ra ≤ r ∧ r ≤ rb) = (ival PB ra (rb + 1) dd).toFinset := by
      ext r
      rw [mem_filter, List.mem_toFinset, (ival_spec (by omega)).2, hPBb]
      simp only [Sset, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4, h5⟩; exact ⟨h4, by omega, h3, h2⟩
      · rintro ⟨h4, h5, h3, h2⟩; exact ⟨⟨⟨by omega, h2⟩, h3⟩, h4, by omega⟩
    have hout : ∀ r ∈ Sset Re y, ¬ (ra ≤ r ∧ r ≤ rb) →
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p = j), Fc ke (tt x r p) = 0 := by
      intro r hr hn
      apply sum_eq_zero
      intro p hp
      exfalso
      simp only [Pset, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨⟨hrp, hpy⟩, hpp⟩, hseg⟩ := hp
      have hr0 : 0 < r := by simp only [Sset, mem_filter] at hr; exact hr.2.pos
      have htt : 1 ≤ tt x r p := by
        unfold tt
        have : 1 ≤ x / r / p := by
          rw [Nat.div_div_eq_div_mul]
          exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hpp.pos)).mpr (by nlinarith)
        omega
      obtain ⟨i1, i2⟩ := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mp ⟨htt, hseg⟩
      rcases not_and_or.mp hn with h | h
      · have := hlo r hr (by omega); omega
      · have := hhi r hr (by omega); omega
    rw [← sum_filter_add_sum_filter_not (Sset Re y) (fun r => ra ≤ r ∧ r ≤ rb)]
    rw [sum_eq_zero (fun r hr => hout r (mem_filter.mp hr).1 (mem_filter.mp hr).2), add_zero, hrs,
      List.sum_toFinset _ (ival_spec (by omega)).1, ← lsum_eq]
    rw [lsum_eq, lsum_eq]
    apply list_sum_modEq
    intro r hr
    obtain ⟨hr1, hr2, hr3⟩ := ((ival_spec (by omega)).2 r).mp hr
    rw [hPBb] at hr3
    have hr0 : 0 < r := hr3.1.pos
    have hset : (Pset r y).filter (fun p => segOf D x r p = j) = (innerL x y D dd PB j r).toFinset := by
      ext p
      rw [mem_filter, List.mem_toFinset, (innerL_spec hdd).2, hPBb]
      simp only [Pset, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hrp, hpy⟩, hpp⟩, hseg⟩
        have htt : 1 ≤ tt x r p := by
          unfold tt
          have : 1 ≤ x / r / p := by
            rw [Nat.div_div_eq_div_mul]
            exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hpp.pos)).mpr (by nlinarith)
          omega
        obtain ⟨i1, i2⟩ := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mp ⟨htt, hseg⟩
        exact ⟨max_le (by omega) (by omega), lt_min (by omega) (by omega), hpp, hpy⟩
      · rintro ⟨h1, h2, hpp, hpy⟩
        have a1 := le_of_max_le_left h1; have a2 := le_of_max_le_right h1
        have b1 := lt_of_lt_of_le h2 (min_le_left _ _); have b2 := lt_of_lt_of_le h2 (min_le_right _ _)
        have := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mpr ⟨by omega, by omega⟩
        exact ⟨⟨⟨by omega, hpy⟩, hpp⟩, this.2⟩
    rw [hset, List.sum_toFinset _ (innerL_spec hdd).1, ← lsum_eq, lsum_eq, lsum_eq]
    apply list_sum_modEq
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := ((innerL_spec hdd).2 p).mp hp
    rw [hPBb] at hp3
    have htt : 1 ≤ tt x r p := by
      unfold tt
      have : 1 ≤ x / r / p := by
        rw [Nat.div_div_eq_div_mul]
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hp3.1.pos)).mpr (by nlinarith [hr2, hp3.2])
      omega
    have hseg := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hp3.1.pos hD0).mpr
      ⟨by have := le_of_max_le_right hp1; omega, by have := lt_of_lt_of_le hp2 (min_le_right _ _); omega⟩
    exact hcp r p hr0 hp3.1.pos htt hseg.2
theorem hhi_of {x y Re rb c : ℕ} (h : x / (rb + 1) / c ≤ rb + 1) :
    ∀ r ∈ Sset Re y, rb < r → x / r / c ≤ r := by
  intro r _ hr
  have : x / r / c ≤ x / (rb + 1) / c := Nat.div_le_div_right (Nat.div_le_div_left (by omega) (by omega))
  omega
theorem hlo_of {x y Re ra c : ℕ} (h : ra ≤ Re ∨ (2 ≤ ra ∧ y ≤ x / (ra - 1) / c)) :
    ∀ r ∈ Sset Re y, r < ra → y ≤ x / r / c := by
  intro r hr hra
  simp only [Sset, mem_filter, mem_Icc] at hr
  rcases h with h | ⟨h1, h2⟩
  · omega
  · have : x / (ra - 1) / c ≤ x / r / c :=
      Nat.div_le_div_right (Nat.div_le_div_left (by omega) hr.2.pos)
    omega
theorem QI_final {x y Re ke D M NS : ℕ} {v : ℕ × ℕ} (hQ : QI x y Re ke D M NS v)
    (hall : ∀ r ∈ Sset Re y, ∀ p ∈ Pset r y, segOf D x r p < NS) :
    ∑ r ∈ Sset Re y, ∑ p ∈ Pset r y, Fc ke (tt x r p) ≡ v.2 [MOD M] := by
  have := hQ.2
  rwa [sum_congr rfl (fun r hr => by rw [filter_true_of_mem (hall r hr)])] at this
end H2EasyI
end

section
open Finset H2Middle H2SegT H2EasyI H2Glue H2P2 H2Pop
namespace H2MiddleRange
def bits (B a b : ℕ) := (Ico a b).filter (fun i => B.testBit i)
def cut (w a b t : ℕ) := max a (min b (w / (2*t+1)+1))
def target (w n : ℕ) := (w/n+1)/2
theorem before {w a b n t : ℕ} (ha : a ≤ n) (hb : n < b) (hn : 0 < n) :
    n < cut w a b t ↔ t < target w n := by
  have h := le_seg (x := w) (c := t+1) hn (by omega)
  rw [show 2*(t+1)-1 = 2*t+1 by omega] at h
  unfold target cut
  omega
theorem bits_split {a b c B : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ n ∈ bits B a c, f n = (∑ n ∈ bits B a b, f n) + ∑ n ∈ bits B b c, f n := by
  have hu : bits B a c = bits B a b ∪ bits B b c := by
    ext n
    simp only [bits, mem_union, mem_filter, mem_Ico]
    by_cases h : n < b
    · simp [h, show ¬b ≤ n by omega, and_assoc, show n < c by omega]
    · simp [h, show b ≤ n by omega, show a ≤ n by omega]
  have hd : Disjoint (bits B a b) (bits B b c) := by
    rw [disjoint_left]
    intro n h1 h2
    exact (mem_Ico.mp (mem_filter.mp h1).1).2.not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  rw [hu,sum_union hd]
def prefixTotal (B w a b k A : ℕ) := ∑ n ∈ bits B a b, Fc k (min (target w n) A)
def cutCount (B a b g W : ℕ) :=
  classSum (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) g W g
theorem cutCount_ok {B a b g W M : ℕ} (hb : b-a ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) : cutCount B a b g W ≡ (bits B a b).card [MOD M] := by
  have hh := classSum_count (s := (B >>> a) % 2^(b-a)) (W := W) hg hm
  apply hh.trans
  apply congrArg (fun n => n % M)
  unfold cntBits bits
  apply card_bij (fun j _ => a+j)
  · intro j hj
    simp only [mem_filter,mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight] at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hj.2.2⟩
  · intro i hi j hj h
    omega
  · intro n hn
    obtain ⟨hab,hbit⟩ := mem_filter.mp hn
    obtain ⟨han,hnb⟩ := mem_Ico.mp hab
    refine ⟨n-a, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight]
    exact ⟨by omega, by omega, by simpa [Nat.add_sub_of_le han] using hbit⟩
noncomputable def piece (T B w a b A S g W V : ℕ) :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCount B a u g V) (chunk T g W S))
    (lsum (fun n => chunk T g W (Nat.sub (target w n) A)) (ivalA B u v))
theorem piece_ok {T B w a b A S g W V k M : ℕ} (ht : Matches T A S k)
    (ha : 0 < a) (hab : a ≤ b) (hb : b-a ≤ g*2^V) (hS : S ≤ g*2^W)
    (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A + piece T B w a b A S g W V [MOD M] := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  have hau : a ≤ u := le_max_left .. 
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  let f := fun n => chunk T g W (clip A S (target w n))
  have hmain : prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A +
      ∑ n ∈ bits B a b, f n [MOD M] := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    generalize bits B a b = l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert e l he ih =>
      rw [sum_insert he, sum_insert he]
      exact (chunk_clip ht hS hg hm _).add ih
  refine hmain.trans (Nat.ModEq.add_left _ ?_)
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have full : ∑ n ∈ bits B a u, f n = (bits B a u).card * chunk T g W S := by
    trans ∑ _n ∈ bits B a u, chunk T g W S
    swap
    · simp
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
    change chunk T g W _ = _
    rw [show clip A S (target w n) = S by unfold clip; omega]
  have zero : ∑ n ∈ bits B v b, f n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    have hz : clip A S (target w n) = 0 := by unfold clip; omega
    change chunk T g W _ = _
    rw [hz]
    change classSum (T % 1) g W g = 0
    rw [Nat.mod_one]
    have hz0 (n : ℕ) : classSum 0 g W n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change classSum 0 g W n + ((0 &&& _) >>> n) = 0
        simp [ih]
    exact hz0 g
  have loc : ∑ n ∈ bits B u v, f n =
      lsum (fun n => chunk T g W (target w n-A)) (ivalA B u v) := by
    change _ = lsum _ (ival B u v (Nat.log2 (v-u)+1))
    rw [← sum_ival (B := B) (a := u) (b := v) (le_of_lt Nat.lt_log2_self) (s := bits B u v)
      (fun n => by simp [bits, and_assoc]) (fun n => chunk T g W (target w n-A))]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A+S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    change chunk T g W _ = _
    rw [show clip A S (target w n) = target w n-A by unfold clip; omega]
  rw [full, zero, Nat.add_zero, loc]
  apply Nat.ModEq.add_right
  exact (cutCount_ok (B := B) (a := a) (b := u) (by omega) hg hm).symm.mul_right _
end H2MiddleRange
end

section
open Finset H2Lmo H2Middle H2MiddleRange H2SegT H2Phi H2Masks H2Enum
namespace H2MiddleTotal
noncomputable def rough (y r : ℕ) (PL : List ℕ) := roughMask (y+1) (PL.filter (· ≤ r))
def signTotal (x y r A sg R : ℕ) :=
  prefixTotal (sg &&& R) (x/r) (y/r+1) (y+1) r A
def level (x y r A P N R : ℕ) : ℤ :=
  (signTotal x y r A P R : ℤ) - signTotal x y r A N R
theorem evalSign {x y r A sg R d : ℕ} (hr : 3 ≤ r) (hs : sg < 2^(y+1))
    (hd : y+1 ≤ 2^d) (hA : (x/(y+1)+1)/2 ≤ A) :
    ((enumAcc d (leafMask sg R r y) (y/r+1) []).map
      (fun n => (Φ (x/(n*r)) r : ℤ))).sum = (signTotal x y r A sg R : ℤ) := by
  have hlt : leafMask sg R r y < 2 ^ 2^d := by
    change ((sg &&& R) >>> (y/r+1)) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt ((Nat.and_le_left.trans_lt hs).trans_le
      (Nat.pow_le_pow_right (by decide) hd))
  rw [← sum_enum hlt (s := bits (sg &&& R) (y/r+1) (y+1))]
  · unfold signTotal prefixTotal
    push_cast
    apply sum_congr rfl
    intro n hn
    obtain ⟨hl,_⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hnr := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (show y/r < n by omega)
    have hw := Nat.div_le_div_left (a := x) (show y+1 ≤ n*r by omega) (by omega)
    have he : (x/r)/n = x/(n*r) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm r n]
    rw [phi_Fc hr]
    simp only [target, he, min_eq_left (show (x/(n*r)+1)/2 ≤ A by omega)]
  · intro n
    simp only [bits, mem_filter, mem_Ico]
    change ((y/r+1 ≤ n ∧ n < y+1) ∧ (sg &&& R).testBit n = true) ↔
      y/r+1 ≤ n ∧ ((sg &&& R) >>> (y/r+1)).testBit (n-(y/r+1)) = true
    by_cases h : y/r+1 ≤ n
    · rw [Nat.testBit_shiftRight, Nat.add_sub_of_le h]
      have hh := mask_bit_le (Nat.and_le_left.trans_lt hs) (n := n) (m := sg &&& R)
      tauto
    · simp [h]
theorem level_final {x y r s d M A : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hr : r.Prime) (h3 : 3 ≤ r) (hy : r ≤ y) (hA : (x/(y+1)+1)/2 ≤ A) :
    Inner r (y+1) y x ≡ level x y r A (posMask y s PL) (negMask y s PL) (rough y r PL) [ZMOD M] := by
  have he := inner_eq (x := x) (M := M) hPL hs hd hr hy (fun n => Φ (x/(n*r)) r) (fun _ _ _ => rfl)
  rw [evalSign (A := A) h3 (posMask_lt ..) hd hA, evalSign (A := A) h3 (negMask_lt ..) hd hA] at he
  exact he
theorem level_zero (x y r P N R : ℕ) : level x y r 0 P N R = 0 := by
  simp [level, signTotal, prefixTotal, Fc]
noncomputable def increment (x y r A S g W V T P N R : ℕ) : ℤ :=
  (piece T (P &&& R) (x/r) (y/r+1) (y+1) A S g W V : ℤ) -
   piece T (N &&& R) (x/r) (y/r+1) (y+1) A S g W V
theorem level_step {x y r A S g W V T M P N R : ℕ} (hr : 1 ≤ r) (ht : Matches T A S r)
    (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    level x y r (A+S) P N R ≡ level x y r A P N R +
      increment x y r A S g W V T P N R [ZMOD M] := by
  have hle := Nat.div_le_self y r
  have hh (sg : ℕ) := piece_ok (w := x/r) (B := sg &&& R) (a := y/r+1) (b := y+1)
    ht (Nat.zero_lt_succ _) (Nat.succ_le_succ hle) ((Nat.sub_le ..).trans hy) hS hg hm
  have h := ((Int.natCast_modEq_iff).mpr (hh P)).sub ((Int.natCast_modEq_iff).mpr (hh N))
  push_cast at h
  convert h using 1 <;> simp only [level, increment, signTotal] <;> ring
end H2MiddleTotal
end

section
open Finset H2Middle H2MiddleRange H2MiddleTotal H2Masks H2Seg H2Demo
namespace H2MiddleSweep
noncomputable def prior (y k : ℕ) (PL : List ℕ) :=
  roughMask (y+1) (PL.filter (· < k))
def nextR (R y p : ℕ) := Nat.land R (cEntry (Nat.add y 1) p).2
theorem nextR_ok {y p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hp : p.Prime) (hy : p ≤ y) :
    nextR (prior y p PL) y p = rough y p PL := by
  have hpos (f : ℕ → Bool) : ∀ n ∈ PL.filter f, 0 < n :=
    fun n hn => ((hPL.mem n).mp (List.mem_filter.mp hn).1).1.pos
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < y+1
  · apply Bool.eq_iff_iff.mpr
    change ((prior y p PL &&& cpat p (depthC (y+1) p) (y+1)).testBit j = true) ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_cpat hp.pos (depthC_spec hp.pos) hj,
      decide_eq_true_eq, prior, rough, testBit_roughMask hj (hpos _), testBit_roughMask hj (hpos _)]
    constructor
    · rintro ⟨h1,h2⟩ q hq
      have ⟨hm,hb⟩ := List.mem_filter.mp hq
      have hle : q ≤ p := of_decide_eq_true hb
      by_cases he : q = p
      · simpa [he] using h2
      · exact h1 q (List.mem_filter.mpr ⟨hm,decide_eq_true (by omega : q < p)⟩)
    · intro h
      refine ⟨fun q hq => ?_, h p (List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp,hy⟩,by simp⟩)⟩
      have ⟨hq,hb⟩ := List.mem_filter.mp hq
      have hlt : q < p := of_decide_eq_true hb
      exact h q (List.mem_filter.mpr ⟨hq,decide_eq_true hlt.le⟩)
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show y+1 ≤ j by omega)
    have h1 : nextR (prior y p PL) y p < 2^j :=
      (Nat.and_le_left.trans_lt (roughMask_lt _ _)).trans_le hb
    have h2 : rough y p PL < 2^j := (roughMask_lt _ _).trans_le hb
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
theorem gap {y a p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hap : a ≤ p)
    (hn : ∀ q, a ≤ q → q < p → ¬q.Prime) : prior y a PL = prior y p PL := by
  unfold prior
  congr 1
  apply List.filter_congr
  intro q hq
  have hp := ((hPL.mem q).mp hq).1
  have h : q < a ↔ q < p := ⟨fun h => by omega, fun h => by
    by_contra! h'
    exact hn q h' h hp⟩
  simp [h]
theorem succ_prior (y p : ℕ) (PL : List ℕ) : prior y (p+1) PL = rough y p PL := by
  unfold prior rough
  congr 1
  apply List.filter_congr
  intro q _
  simp [Nat.lt_succ_iff]
noncomputable def sweep (x y A S g W V P N : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | p::ps,T,R =>
    let R' := nextR R y p
    let val := if 17 ≤ p then increment x y p A S g W V T P N R' else 0
    val + sweep x y A S g W V P N ps (clr A T p (depthOf S p) S) R'
noncomputable def total (x y A P N : ℕ) (PL ps : List ℕ) :=
  (ps.map (fun p => if 17 ≤ p then level x y p A P N (rough y p PL) else 0)).sum
def Covers (a b : ℕ) (ps : List ℕ) :=
  ps.Pairwise (· < ·) ∧ ∀ p, p ∈ ps ↔ p.Prime ∧ a ≤ p ∧ p < b
theorem sweep_step {x y A S g W V P N M b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    total x y (A+S) P N PL ps ≡ total x y A P N PL ps +
      sweep x y A S g W V P N ps T (prior y a PL) [ZMOD M] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      have hmem := (he q).mpr ⟨hq,hqa,by omega⟩
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        have := (he q).mpr ⟨hpr,by omega,hub⟩
        exact (List.mem_cons.mp this).resolve_left (by omega)
    have ht' := skip_spec ht (by omega) hap hgap
    have htail := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
    have hs' := level_step (x := x) (y := y) (P := P) (N := N) (R := rough y p PL)
      (by omega : 1 ≤ p) ht' hy hS hg hm
    simp only [total, List.map_cons, List.sum_cons, sweep] at htail ⊢
    rw [gap hPL hap hgap, nextR_ok hPL hp (by omega)]
    rw [succ_prior] at htail
    by_cases h17 : 17 ≤ p
    · simp only [if_pos h17]
      exact (hs'.add htail).trans (by apply congrArg (fun z : ℤ => z % (M:ℤ)); ring)
    · simp only [if_neg h17, zero_add]
      exact htail
end H2MiddleSweep
end

section
open H2TargetOrd
noncomputable def incFrom (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih a => Bool.rec false (ih p) (Nat.blt a p)) l
theorem incFrom_spec : ∀ (l : List ℕ) (a : ℕ), incFrom l a = true →
    (∀ q ∈ l, a < q) ∧ l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p t ih =>
    intro a h
    have h' : Bool.rec (motive := fun _ => Bool) false (incFrom t p) (Nat.blt a p) = true := h
    cases hb : Nat.blt a p with
    | false => rw [hb] at h'; exact absurd h' (by simp)
    | true =>
      rw [hb] at h'
      have hap := Nat.blt_eq.mp hb
      obtain ⟨h1, h2⟩ := ih p h'
      refine ⟨fun q hq => ?_, List.pairwise_cons.mpr ⟨h1, h2⟩⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hap
      · exact lt_trans hap (h1 q hq)
set_option maxRecDepth 200000 in
def sortedB22301 : incFrom (primes 22301) 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
def sortedB31110 : incFrom (primes 31110) 0 = true := by decide +kernel
theorem sorted22301 : (primes 22301).Pairwise (· < ·) := (incFrom_spec _ _ sortedB22301).2
theorem sorted31110 : (primes 31110).Pairwise (· < ·) := (incFrom_spec _ _ sortedB31110).2
end

section
open Finset H2Middle H2MiddleTotal H2MiddleSweep H2Masks H2TargetOrd
namespace H2MiddleChain
def primesIn (PL : List ℕ) (Re : ℕ) := PL.filter (fun p => decide (3 ≤ p ∧ p < Re))
theorem covers {y Re : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : PL.Pairwise (· < ·)) (hRe : Re ≤ y+1) : Covers 3 Re (primesIn PL Re) := by
  refine ⟨hs.filter _,fun p => ?_⟩
  simp only [primesIn, List.mem_filter, hPL.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
  · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
noncomputable def state (x y Re s A : ℕ) :=
  total x y A (posMask y s (primes y)) (negMask y s (primes y)) (primes y) (primesIn (primes y) Re)
noncomputable def value (x y Re s A S g W V : ℕ) :=
  sweep x y A S g W V (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
theorem start (x y Re s : ℕ) : state x y Re s 0 = 0 := by
  simp [state,total,level_zero]
theorem step {x y Re s A S g W V M : ℕ}
    (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110) (hsort : (primes y).Pairwise (· < ·))
    (hRe : Re ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W)
    (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    state x y Re s (A+S) ≡ state x y Re s A + value x y Re s A S g W V [ZMOD M] :=
  sweep_step (primes_ok hy0 hy1) hRe hy hS hg hm _ le_rfl
    (covers (primes_ok hy0 hy1) hsort hRe) (initial A S)
theorem finish {x y Re s d A M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y+1) (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hA : (x/(y+1)+1)/2 ≤ A) :
    (∑ p ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner p (y+1) y x) ≡ state x y Re s A [ZMOD M] := by
  let l := primesIn (primes y) Re
  have hPL := primes_ok hy0 hy1
  have hl (p : ℕ) : p ∈ l ↔ (p.Prime ∧ p ≤ y) ∧ 3 ≤ p ∧ p < Re := by
    simp [l,primesIn,hPL.mem]
  have he : (Ico 17 Re).filter Nat.Prime = l.toFinset.filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter,mem_Ico,List.mem_toFinset,hl]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩; exact ⟨⟨⟨hp,by omega⟩,by omega,h2⟩,h1⟩
    · rintro ⟨⟨⟨hp,_⟩,_,h2⟩,h1⟩; exact ⟨⟨h1,h2⟩,hp⟩
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply H2Masks.sum_modEq
  intro p hp
  change p ∈ l.toFinset at hp
  obtain ⟨⟨hpr,hpy⟩,h3,_⟩ := (hl p).mp (List.mem_toFinset.mp hp)
  by_cases h : 17 ≤ p
  · simp only [if_pos h]
    exact level_final hPL hs hd hpr h3 hpy hA
  · simp [h, Int.ModEq]
end H2MiddleChain
end

section
open Finset H2Middle H2MiddleTotal H2MiddleRange H2MiddleSweep H2Masks H2Seg H2Demo
namespace H2MiddlePrune
theorem frozen {x y r A S P N : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hr : 0 < r) (hy : r ≤ y) (h : x/r/(2*A+1) ≤ r) :
    level x y r (A+S) P N (rough y r PL) = level x y r A P N (rough y r PL) := by
  have hsign (sg : ℕ) : signTotal x y r (A+S) sg (rough y r PL) = signTotal x y r A sg (rough y r PL) := by
    unfold signTotal prefixTotal
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn,hbit⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
    have h1 := (Nat.le_div_iff_mul_le hr).mpr (show 1*r ≤ y by simpa)
    have h2 : n ≠ 1 := by omega
    rw [Nat.testBit_and,Bool.and_eq_true] at hbit
    have hb := (testBit_roughMask hn2 (L := PL.filter (· ≤ r))
      (fun p hp => ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos)).mp hbit.2
    have hgt : r < n := by
      by_contra! hnr
      have hp := Nat.minFac_prime h2
      have hsmall := Nat.minFac_le (show 0 < n by omega)
      exact hb n.minFac (List.mem_filter.mpr ⟨(hPL.mem _).mpr ⟨hp,by omega⟩,
        decide_eq_true (by omega : n.minFac ≤ r)⟩) (Nat.minFac_dvd _)
    have he := H2P2.le_seg (x := x/r) (p := n) (c := A+1) (by omega) (by omega)
    rw [show 2*(A+1)-1 = 2*A+1 by omega] at he
    have hA : target (x/r) n ≤ A := by unfold target; omega
    rw [min_eq_left (by omega), min_eq_left hA]
  unfold level
  rw [hsign,hsign]
theorem frozen_total {x y A S P N q : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hq : 0 < q) (h : x/q/(2*A+1) ≤ q) (l : List ℕ) (hl : ∀ r ∈ l, q ≤ r ∧ r ≤ y) :
    total x y (A+S) P N PL l = total x y A P N PL l := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨hqr,hry⟩ := hl r hr
  have hx := Nat.div_le_div_right (c := 2*A+1) (Nat.div_le_div_left (a := x) hqr hq)
  rw [frozen hPL (by omega) hry (by omega)]
noncomputable def fastSweep (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then increment x y p A S g W V t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R
theorem fast_ok {x y A S g W V P N M b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    fastSweep x y A S g W V P N ps T (prior y a PL) ≡
      sweep x y A S g W V P N ps T (prior y a PL) [ZMOD M] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      rcases List.mem_cons.mp ((he q).mpr ⟨hq,hqa,by omega⟩) with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        exact (List.mem_cons.mp ((he q).mpr ⟨hpr,by omega,hub⟩)).resolve_left (by omega)
    by_cases hf : x/p/(2*A+1) ≤ p
    · have heq := frozen_total (S := S) (P := P) (N := N) hPL hp.pos hf (p::ps) (fun r hr => by
        have hry := ((he r).mp hr).2.2
        rcases List.mem_cons.mp hr with rfl | h
        · omega
        · have := hlt r h; omega)
      have hsw := sweep_step (P := P) (N := N) (x := x) hPL hb hy hS hg hm (p::ps) ha hc ht
      rw [heq] at hsw
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD M]
      rw [Nat.ble_eq.mpr hf, if_pos rfl]
      exact Int.ModEq.add_left_cancel' (total x y A P N PL (p::ps)) (by simpa using hsw)
    · have ht' := skip_spec ht (by omega) hap hgap
      have hi := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
      rw [succ_prior] at hi
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD M]
      rw [if_neg (fun h => hf (Nat.ble_eq.mp h))]
      simp only [sweep, gap hPL hap hgap, nextR_ok hPL hp (by omega)]
      exact hi.add_left _
end H2MiddlePrune
end

section
open H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle
namespace H2MiddleRun
noncomputable def blockValue (x y Re s g V A S W : ℕ) : ℤ :=
  fastSweep x y A S g W V (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
noncomputable def run (x y Re s g V S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValue x y Re s g V a S W) (ih (Nat.add a S))) n A
theorem chain {x y Re s g V S W M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hsort : (primes y).Pairwise (· < ·)) (hRe : Re ≤ y+1) (hy : y+1 ≤ g*2^V)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) (n A : ℕ) :
    state x y Re s (A+n*S) ≡ state x y Re s A + run x y Re s g V S W n A [ZMOD M] := by
  induction n generalizing A with
  | zero => simp [run, Int.ModEq]
  | succ n ih =>
    have h := step (x := x) (A := A) (s := s) hy0 hy1 hsort hRe hy hS hg hm
    have hPL := primes_ok hy0 hy1
    have hf : blockValue x y Re s g V A S W ≡ value x y Re s A S g W V [ZMOD M] :=
      fast_ok hPL hRe hy hS hg hm _ le_rfl (covers hPL hsort hRe) (initial A S)
    have h' := h.trans (hf.symm.add_left _)
    rw [show A+(n+1)*S = (A+S)+n*S by ring]
    change _ ≡ state x y Re s A + (blockValue x y Re s g V A S W + run x y Re s g V S W n (A+S)) [ZMOD M]
    rw [← add_assoc]
    exact (ih (A+S)).trans (h'.add_right _)
end H2MiddleRun
end

section
open H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle H2MiddleRun
namespace H2MidLit1
def PL : ℕ := 267784510865627559837990493698699850393522838910026253678093624166408339300089633111480912963758292472206001773785252811251083430147401880279894716919047493484162824325140595977062379726626383279298738076297566980062219723156019246878353519008954514438041784103323431158982629586022879795969476056615955895782067439635223721344748547667801277694876315983853138586862324375763501345587590281284076830654366942119962322317644106566032367619272758784177095733700381940336615913836967937581311202054861001005544799284338840064001722620446986797190978827354337984100994220594736559786445584205043633031741524863011726166114799307129361864630835040928064062768850759937208224254907508673549426921894319469342523851206920620840915338924170060859118372903224330513623081559691050083167190953163815903051102476524985694736351724892341288578107254540469820285096083350752316384353304301136108698581833045128425593480478728156886949013769589944213668518986163559679106897935911917813556425644102765923805258658281625765813798701932663764763506552246579280263151488870101508646490973515151026351421929375544637141994939018144632827276112215698694460224044451815989865180819498269772387841768403155349968545142787299689894839196905662103256368118392578134008441167571100726799298999370449913134138473610731644182404224968418304101358947611924011551012297663508879940586147873392484713498594939732614886288622144152724395118605271033701667598966255807366830220728355495979720386438024849501633342431799680653896343661711314893070029684330598175366102412892884260409241228230809469192475771979458995735691311595751805796355859994859040798048844371475038565915878226163522791349234372739215740991716044078760463614128161406569013126011199012338319907752550437097353114279033013410454188652318184703858694092880534081953074626686220025583424910088046606104275031578958961746691734935567129507747618710368526385322920125628359080594516923470130553896627568364567260545155299331018843478251177850345926135013961137539730517940022556862365263707077705771841405783113343773712361494023598651335678256396831206122207182647565586770907688986643228909924861825638566564411185216887451451553570599728276479989852339610618579246350146402779194902133415659451598066537467217813379316028535968830372244351478058322438920844962688689102166615741110995025690338119047270641807630816670659223684201330386217634891722712866472478097148095529163745660038027357276069691333739099613020392031829264929718177525538392996352513867224610850666607405551519058376983876381537370683469825385912286257621544641942027780487689580267799364554764595042961670147844914751077823945904005632734982946958483358781871793790036657014606254809387777903763331381337534252568793309211851303504310471578176737938130205572896484129016798767966356968894604695549861847860126926647869829197512309782048507040075181491390295683846292227276412550477790041249787284238645763799610418585674185577392339524024014781752574377796430407063297311713285173509801424205255201023987268168611049738109780215015852538687009334185558849665613720919686694143635789770353246982318572533564666490720257571822630569426701924165431490187157297231644938981424255560832841103070371289682222578380899128117857639224409233775095149480040989691776195199063266317529531117620517059975152044002128733985306197706362797387646292148885364188436368921874889301110036947752331905993610791780319268936287698582915953436555506813777188422034992389164508627914969619685753900247901722145870749515255119659545575418787679001052172641545177265482755344895064623535571182496591548477238466177797340363161512299874353459682307198990537793120228331410093209932213342812586200642551043714148067909843711270400574511950916065042881957601020377006030185523887033412886148247310016524343276825420840542360101725596283856676744566423767911244595318927662569763539306432734055779413565277997256221426522183555557391159625077268308069917482920308879488852701905284000022550266041486402612626444800262287769412258675334001115426775594784817099937638039894298048057384988301604193929388495816037899345933476165340554608656971838379326258729169637452170502526504504334438672174681636901568133346607882304021096896178083018195552732825657251351580412550386289494450604841262199001913440265097929621507441860533975790963605317541705754863280525694307699878184158035524125615126921446999553915939797964673365577949937577430657075756186880861990666330655604766479511506859448528658507259218859521039425365246708605147410513690201196983064667554177103297318029456145431061743956013356374056007053095212211625632983652981464649710136002254321234135038513806976321532981517370929292547819472320676248391849557578698401006402428115599179243501459752446398182268941236522497739460656663190575580678807707392824545280946328555403490931014958878099715094103197077351667927658076346236098051043739383504812384684163943390492051380430586109580685968758746120628500919613139429706929040604561123877770260883861997404588063782278690655475174800442641895200942220454030617850455491490778073279865879243793743748437761886221673808626545400693040109345760435280003678463943116721878433086528993804997273174282743754305943896524417396752923344092882953230290011086625837486459358000632728565909128630168427709075914418117505086283362312483284185426952773135094073651865565213329673299620521997105275853979597226911781321541741776124805980488708171448657045258269335266647065617018647603710764499426696000779929201414235676537071791932380076557974579851103630186830840791756060634572410267511940350720369841359104738976365443741500863060907563966355382557730247981332797282852742331464042145422836958804832732978987001805292593084214909435891371303183164854432528506154047663697056747217436015906700718278507862235929942263085133770485439938406244865181950090647458964581275410236085820689923671601357289419882114445789698088964519840711389378892226407964332688428136598294929136921605740851567957631256628713248192428492992796086156380054538961326541676607318143535780965065100078898126756855356868500722958307424220082927239567488138054992794858988321676824304783392861459144984992135067559791375005345393018999291523373562526934303273935230897638147400015342833507346814202689714269246968099459114870032245049186013112436956215806048704964630135141642520305230129318280088980207404489291994843591959044302991309875993972959493303940482573742539138478246157154640845496522688064310133933793657622313232172408746866529746880112857916054015620271585831451483933800750516903183875379306914879464996075354103435454308288406272967071558497220480121138931321437346029220963685651908904990240763078210165536885236225016257987269249759969353450562
def NL : ℕ := 1643329750428903471545085387935687612814142306931033322823490959845005500486118620633443595405654307332311072558993558465820478961064791662883247152138491840271315468164841542010005849888191517989511294178597575071676464718845389994843763815052716900330957561525135859001504126371535423468225019564792897974723044759701324072370683586567287011992723823093143975624974913542660079345845039313190707504871898222575631730420396260469595174584303524373817157915161058842187703109455676589722887678859047186133243924232653633768452935149461721625474937508631715676615227929905983480496181258396824830425778011516675536194036294352727188674728648762768640358243589107818230656797202176579910841240409990539883339149887207419733459700683065143332494017919281825792671616159010692963655396938281892221462733637364883076015766121685695109468784239584866784516110023081549641271992598518796905412733290186721547098130336110382964843485994317175642317669311742284689895081149000733220759612664802598550432637283020386462561730054324241981935886534318758171040549387179504273759459621503586033518962463535752279968980082052337080794945859216472015926442924861768611862201551659684717462174686860659724217928661858846508902298364952968905764840846769536415545938613548618020139350420227491994848647091880053018112053226440109186020400162660230779601432825437964670082477006141261019197660880506080009380694756567653967912191117248704721191882833193346604277200448640866086648791727546158061463036623607610312769190534918719332228276709697759139142229221842054356365170944173642382244215274492722027847617077168560547788711620394543805038687407731823985936653040047001739526636683134408744481322826204285608111612073378017576875424198671150962544604355048098649124651676317964205903190337798836854589743237394332848635832213718784197398454771098056943889714570960054179367855868319595479501985900793735878863796753394887404893112465297698780688834342972519707021548633751074105927502299030823089682092936868144536955862860249124581841481840594082469194466690905038021131010112945520936519038398048564300830826781373519399459110567591049013961755103857685815092623562200141226506270036245495869011744157268936230137365723788811975101107694495815259954612118120789719174701398759245349211068879117996237879894220579134346706791106133918882442401627384398944924663233692753118332368071858296394136785242094408490702884957534149269213931280977702523866619564245908899091312909416074147435890107287831097693167595533102980287600353426643312393323027227690818693527833194932129717235630016159664956752515095898910442779987677462342321982315908961681432759120574336736330097215476778994133690330272341404884459426319219567797594736715443003042602815050567479824982382222427162113604391173306088470556755452729730911767733551725932302251399551231695605012911888796934922504632981144907708061151019984293024929306875800455135280943596499607683679358371373504291068596750527714684484023594704072308135269464307262712088755877047318603640533838482469057450858495894172338021866655008588011955040978671129783830742191392180244460217562484673583984764275301421371627384167123946209353162661090724646122810182221012678274459296041191561601244578854017099036425863133959893967146423377563957876337136868843215540258220215630059726856842914324656559045180672789118170494479574191144416071747210033827874901533063578130662681514229827394882822416522998652255585035668504949406991742216545796859739370766398444398620252737247459549493034550067411106742665299939819912065410129778910482053300681810904017382921386548089197334575742417346378823837698654977073689927104525024677639625756724160856536871838723499190560245200827882935113509804174436676066127410640838419308610207126821258691559585246709815193700404417977891886922480555458629100337992483231065046084666383186956689372524689775646947881276617606290282014135043146883969603612961513414894876571033742462690092111936077166535416021662927979218778148561561246944348156405465051112470842523873425571825157625968480383857829558748946787018349164922422810400919411479459143123370106441727873503851057326846617882248969205742817092057554707219580874399600029163199169525036814802981442667297956696226893469648817118100562900989594633087967476262887939356403541612856948529870658073995481796069530217341256148326034286358318249163685681872200996334897456279499563108641382693316958643861957612073774878195617976691336828716301307383315254368529274734023650343226102413303265672333302131644121601660056868607701958961541521780238405475698233291086830578656554243645426500504802780746744390634653887549059719527138124916617888614676526624986583644104758509925214393310938972978069105348095103544366272781472468587352747235191424361533142457024458463528140013317620908669346843279091032111751816669447552054960461319298395186921399213743630245642803056946356428464273787573895419123564106885781441329113193662961816192089520700736430108295378534911759519807872167519786357067295107585811256435975448530695451566580527104807297621844908019795596408334715648072909660408042527935111254624810295653217040210139251853727779637490510615876754215144123492919369697902750840221999015175765945480188177041868699910560887242047193352908182470126303912615854324833256272493589055938851748776416883024071579193933658837730034619476359786086868789203075699840176956078850618288226751797263871818317995287452084197741486779370779021916935020178386195285278302412580069817904478112444478866647590783339215904432424900216374604832034663685624359166877997976257024667469418799803267513092953534287985577493962298084741317034596881416681256987314678506132711778541546950856674789687774951275308257319119503611346130995200997124624259826434066853918584544280934538885438625224808428831177526502483548337026502517820239266509610256594093079725843541135850557599553451531369121937933301882523434180413444311732152945200109349016775857197680321793477463425242167012680328824996943018701342149501050394835728411676493701670153191672054913436188106047375202400616739577626666562011194448363808679250624335846861681487004363138488749182487605299937824020011818646647757503607739696172062349494322022378464515853969184695452787823325428867111763320013771867324638442527703584066273460881339520042149622896657959267534296106928168700871023890415361508613783961467520855373637718530305912806211757078992378411468838905763546568954337455859745763791465343224132738904877800451129712456245529921784819657118937107975609968692153849926767718397293269932388232346597229296383973409938138126693321351745551792141369186831646132911511637362310323819942942854192981851304298619467204016722316572375391978829004382875775182448812
def RL : ℕ := 248240158032468219330717742099194769232921708620850883625080076274583333460594675156703969909186141647541168120298966051516692791106659712103991096938448681275428058195674696137116109496898762089157171085785643625651783976712421679215477730058922221826831117609548360067838244794148228503667776782282327953046278125110535698754881835851059184435450153491964778780925734507206382684428574580400440360626299661525319094514272272317313570998192517254443896988949934905945350496493189225332205521316053946153270156472023429826314664326195213508140764656735630214520860708456478135083392158916539455523921941249578319419282205608962684273053067870886747062559057310079380403524269853586732549975624213439823087665386025694608415796056213620399681269687202718461550956852048980699652286566307863762557872079161081933626497989304304296466079146872126173496353773457558911048603539043744041203532553798808057101346930614182952909874922879028636865617992273068660266257573436476821453164652000436344978491983142816278057610218025994782595660928287668173332762725544377168896739803733445836932304464394572166602539947380856670482047727794824509691845172246626218275422754343476918815482345288270088697114813636549688221816918729783366909296658124472123916979305982383064909363923729855548505084520212906253664381767047288266787883540724118357125682893807694322520566619216911917161004011371771955324064504845054861484932512122894986976848927777511996798045108075029521067583226703403368743537357782300914759372744558333128642083739527518231798679518659452716777999450337048499316396377629120263085008630011692658619975402213048128678370371707569821946387762415709881358258067694707916978303379399641902755147416597200699686111772341537180454083487643847303915774078908841066779558382165223078631075972414420422695669902746620696878475611803687285875848620507657260699305398058755943206670899401448587864903965735924932603605763848919105684060386567866791788914135021840646711889372164667013505896822034348854669945159650207377015880583733944234600953658478548249700482318865677555608416814415578622127001057090232523335546477642021456903657327410399059939006155235005963624861737809374611974347274560800997403381183118302407115686467399515078985101415269664928766450461251937060661645508104675998644729342546677603398480447737505458021075753505527053431048556629818798327190622721143840957316679719729902868026926735509335500413641655744717690448023682105448472971448166604641157112441629841368222382028020582885643469587386691546709174699515500706097435062491594041110322961839840430995480651698630383505790954383148333488776811588185176255793333580593437847917638275601726297611864937107968553938842149978594975072056461199599101565815825556898965140557689152987118672688297575064704717989463558758979297225860646088947172148891887396329458081657829206936041690144319515944768245051255472798744261577731242333912887210670463426583443797219247448018973821344342528050236428971158010943429900803671461865255521277067088257181244406229904692536051771997119057125167198207167555211138653942421581934022631932720913706914601980437878817164239871504873164747359534721043751148999047991146896181397101279833558018024403098772360129031670386929200862222631462207290779056242320019916260289602792192021288792679435069449026566236895058987504236313357534704083014984037133443248356485972154836398848459913655505616468515589990869623003700713788247367703308370565542529077613178308603815862741559286908461643151527444737469817510938190470047620240237165071774479386872704935975036118354975512124089229454318772700093511504488210449956245060136627353472633084768033777699742188371540560197494507773870019134694310102849910697205482187482688169654629338014356082216657625551045524417535932047645122976299210960770956216553104656238066532990340176689651070158876994345074077187599752932217970109191207040374437171678438984671010807287604662493357337550754556268076669966295364693985079423231932416913852398308993383618501518778842668576974431672993035796919540847702125299768795451774998700412321229985512943728971450171320937288653225154285561020048612198178392760243037840945240892079418942964912588709405516464243497530752676250481142497978495064163041484127660978562521168564125838572776534903374698512627329644974350499737489039949134687489996970549324866209201782658498340446716462820591044471760357618721508494531057483442470914409716461627692072248652311029236568157057550949256012174805081137002861397757257690838589948449172312311507289263234147249820207974026345042986931741163039827738425553664051390888008563543361138606370007702972280775163425951633575716886398746212089749748439811368418697011591071458118422788753203680633197890179490199791819104583499360685613831799220188650759078436321858030807955042729389929274486164377552975815166036388906229103860891575567333178410595016503948088535235298551668871827953691236895437950582286256619157208229311647143095052034996732661590940312979293099265808589148891348039313818568785169703438080017717967959406941803235175151009565762384842885644719694482046928849526327361826283035586139720545799953032895124406664000876192800414277058992617977243943596092631555912698420558348536942181171757093317925191471404256985068314511119585513878634605796657221553570075858645885158017619479578045428465256971648996893853687194754829560427216441972679429953297284538412437838397707354291308704452955059796856255034570973112945372070737048606667024025560317417868356883878437981742551284779683586611015632347535918050707390233280504448067658868102697109479721935755488676792075780085560120767841985206639848712646782785494105345936170626077862763925452349972379063783079254508340363823364551653717620462978008868975487006944447688668966287382704686343636727050489976414078797212314523777001293547686842964588442106239531024696153875983952239492972107738564138811702994519071507737173130590753346241808303141151463612137171441886864705768727423560321585468382224102523173526802905395418659964062915608029477359135694682163536369524031991502001079947719669775574796403044125784379215974423271616893324502128995628369228544056762538318617747013211437728172082760854226073976995434709133223602813691584160111264785786155082780379487834220997966550331098445063783034213739905466581342670918298977806490187289160096028552955908923991016389975293907243393709813905826390628754384922596009981757096202721607599574956156296027134231463127611744208479787850902690447355719934265971297194131057247233800187499047347301289449806389746312356814893889285905291008772020354367741856559095311502277867496649960597799221022968606352133336079919211941966253824062440003101811415848248262890938676598713002
def ML : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823]
set_option maxRecDepth 200000 in
theorem PL_eq : PL = posMask 22301 148 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NL_eq : NL = negMask 22301 148 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RL_eq : RL = prior 22301 3 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem ML_eq : ML = primesIn (primes 22301) 1825 := by decide +kernel
noncomputable def blockValueL (g V A S W : ℕ) : ℤ :=
  fastSweep 11092009835083 22301 A S g W V PL NL ML (Nat.sub (Nat.pow 2 S) 1) RL
noncomputable def runL (g V S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL g V a S W) (ih (Nat.add a S))) n A
theorem runL_eq (g V S W n A : ℕ) : runL g V S W n A = run 11092009835083 22301 1825 148 g V S W n A := by
  have hb : ∀ a, blockValueL g V a S W = blockValue 11092009835083 22301 1825 148 g V a S W := by
    intro a; unfold blockValueL blockValue; rw [PL_eq, NL_eq, ML_eq, RL_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL g V A S W) (runL g V S W n (Nat.add A S)) =
      Int.add (blockValue 11092009835083 22301 1825 148 g V A S W) (run 11092009835083 22301 1825 148 g V S W n (Nat.add A S))
    rw [hb, ih]
end H2MidLit1
end

section
namespace H2Mid1
open H2MiddleRun H2MiddleChain H2TargetOrd
abbrev Q (a : ℕ) (v : ℤ) := state 11092009835083 22301 1825 148 a ≡ v [ZMOD 9]
abbrev E (S W n a : ℕ) (v : ℤ) : Prop :=
  H2MidLit1.runL 6 13 S W n a % 9 = v
theorem q0 : Q 0 0 := by rw [Q, start]
theorem next {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 6*2^W) (he : E S W n a c)
    (hq : Q a b) (hd : (b+c)%9 = d) : Q (a+n*S) d := by
  have h := chain (x := 11092009835083) (Re := 1825) (s := 148) (V := 13)
    (by decide) (by decide) sorted22301 (by decide) (by decide) hc
    (by decide) (by decide : 2^6 ≡ 1 [MOD 9]) n a
  have hh : run 11092009835083 22301 1825 148 6 13 S W n a ≡ c [ZMOD 9] :=
    (Int.mod_modEq _ _).symm.trans (show run 11092009835083 22301 1825 148 6 13 S W n a % 9 ≡ c [ZMOD 9] from (H2MidLit1.runL_eq 6 13 S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
end H2Mid1
end

section
namespace H2FastLog
def lgStep : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
  (fun D ih m => Bool.rec (Nat.add (Nat.pow 2 D) (ih (Nat.shiftRight m (Nat.pow 2 D))))
    (ih m) (Nat.beq (Nat.shiftRight m (Nat.pow 2 D)) 0))
theorem beq_f {a : ℕ} (h : a ≠ 0) : Nat.beq a 0 = false := by
  cases hb : Nat.beq a 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h
theorem log2_shift {m k : ℕ} (h : m / 2 ^ k ≠ 0) :
    Nat.log2 m = k + Nat.log2 (m / 2 ^ k) := by
  have hm : m ≠ 0 := by
    intro h0; apply h; simp [h0]
  have h1 := Nat.log2_self_le h
  have h2 := @Nat.lt_log2_self (m / 2 ^ k)
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt hm]
    have : m < (m / 2 ^ k + 1) * 2 ^ k := by
      have := Nat.lt_div_mul_add (a := m) (b := 2 ^ k) (by positivity)
      nlinarith [Nat.div_add_mod m (2 ^ k), Nat.mod_lt m (show 0 < 2 ^ k by positivity)]
    calc m < (m / 2 ^ k + 1) * 2 ^ k := this
      _ ≤ 2 ^ (Nat.log2 (m / 2 ^ k) + 1) * 2 ^ k := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (k + Nat.log2 (m / 2 ^ k) + 1) := by rw [← pow_add]; ring_nf
  · rw [Nat.le_log2 hm]
    calc 2 ^ (k + Nat.log2 (m / 2 ^ k)) = 2 ^ Nat.log2 (m / 2 ^ k) * 2 ^ k := by
          rw [pow_add, mul_comm]
      _ ≤ m / 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ h1
      _ ≤ m := Nat.div_mul_le_self m _
theorem lgStep_eq : ∀ (D m : ℕ), m < 2 ^ 2 ^ D → lgStep D m = Nat.log2 m := by
  intro D
  induction D with
  | zero =>
    intro m hm
    have : m = 0 ∨ m = 1 := by simp at hm; omega
    rcases this with rfl | rfl <;> rfl
  | succ D ih =>
    intro m hm
    show Bool.rec (motive := fun _ => ℕ) (Nat.add (Nat.pow 2 D) (lgStep D (Nat.shiftRight m (Nat.pow 2 D))))
      (lgStep D m) (Nat.beq (Nat.shiftRight m (Nat.pow 2 D)) 0) = _
    have hs : Nat.shiftRight m (Nat.pow 2 D) = m / 2 ^ 2 ^ D := by
      show m >>> 2 ^ D = _
      exact Nat.shiftRight_eq_div_pow m _
    rw [hs]
    by_cases h0 : m / 2 ^ 2 ^ D = 0
    · have hb : Nat.beq (m / 2 ^ 2 ^ D) 0 = true := by rw [h0]; rfl
      rw [hb]
      apply ih
      rcases Nat.lt_or_ge m (2 ^ 2 ^ D) with h | h
      · exact h
      · exact absurd h0 (Nat.ne_of_gt (Nat.div_pos h (by positivity)))
    · have hb : Nat.beq (m / 2 ^ 2 ^ D) 0 = false := beq_f h0
      rw [hb]
      show 2 ^ D + lgStep D (m / 2 ^ 2 ^ D) = _
      rw [ih, log2_shift h0]
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      convert hm using 2
      rw [pow_succ]; ring
theorem lgStep_shift {m : ℕ} (D : ℕ) (h0 : Nat.shiftRight m (2 ^ D) = 0) :
    lgStep D m = Nat.log2 m := by
  apply lgStep_eq
  change m >>> 2 ^ D = 0 at h0
  rw [Nat.shiftRight_eq_div_pow] at h0
  rcases Nat.lt_or_ge m (2 ^ 2 ^ D) with h | h
  · exact h
  · exact absurd h0 (Nat.ne_of_gt (Nat.div_pos h (by positivity)))
def flogBig (m : ℕ) : ℕ :=
  Bool.rec (Nat.log2 m) (lgStep 16 m) (Nat.beq (Nat.shiftRight m 65536) 0)
theorem flogBig_eq (m : ℕ) : flogBig m = Nat.log2 m := by
  unfold flogBig
  by_cases h0 : Nat.shiftRight m 65536 = 0
  · rw [show Nat.beq (Nat.shiftRight m 65536) 0 = true by rw [h0]; rfl]
    exact lgStep_shift 16 h0
  · rw [beq_f h0]
def flog (m : ℕ) : ℕ :=
  Bool.rec (flogBig m) (lgStep 6 m) (Nat.beq (Nat.shiftRight m 64) 0)
theorem flog_eq (m : ℕ) : flog m = Nat.log2 m := by
  unfold flog
  by_cases h0 : Nat.shiftRight m 64 = 0
  · rw [show Nat.beq (Nat.shiftRight m 64) 0 = true by rw [h0]; rfl]
    exact lgStep_shift 6 h0
  · rw [beq_f h0]; exact flogBig_eq m
theorem flog_fun : flog = Nat.log2 := funext flog_eq
end H2FastLog
end

section
open Finset H2PrefixProduct H2Pop
namespace H2Grouped
def digit (T g W r j : ℕ) : ℕ :=
  if j < 2^W ∧ T.testBit (g*j+r) then 1 else 0
theorem partField {T g W r j : ℕ} (hg : 0 < g) :
    classPart T g W r / (2^g)^j % 2^g = digit T g W r j := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,testBit_classPart hg]
  by_cases hb : b < g
  · simp only [hb,decide_true,Bool.true_and]
    by_cases h0 : b = 0
    · subst b
      simp only [Nat.add_zero,Nat.mul_mod_right, and_true,
        Nat.mul_lt_mul_left hg]
      unfold digit
      split <;> simp_all <;> grind
    · have hmod : (g*j+b)%g = b := by simp [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb]
      have hone : (1:ℕ).testBit b = false := Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) h0)
      simp only [hmod,h0,and_false,decide_false,Bool.and_false]
      unfold digit
      split <;> simp [hone]
  · have hn : b ≠ 0 := by omega
    have hone : (1:ℕ).testBit b = false := Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hn)
    simp only [hb,decide_false,Bool.false_and]
    unfold digit
    split <;> simp [hone]
def counts (T g W : ℕ) (n j : ℕ) := ∑ r ∈ range n, digit T g W r j
theorem counts_le (T g W n j : ℕ) : counts T g W n j ≤ n := by
  calc
    _ ≤ ∑ _r ∈ range n, 1 := sum_le_sum (fun r _ => by unfold digit; split <;> decide)
    _ = _ := by simp
theorem groups_mod {T g W : ℕ} (hg : 0 < g) (N n : ℕ) :
    classSum T g W n ≡ pack (2^g) (counts T g W n) N [MOD (2^g)^N] := by
  induction n with
  | zero => simp [classSum, pack, counts, Nat.ModEq]
  | succ n ih =>
    have hp : classPart T g W n ≡ pack (2^g) (digit T g W n) N [MOD (2^g)^N] := by
      have h := pack_digits (2^g) (classPart T g W n) N
      simp_rw [partField hg] at h
      exact h ▸ (Nat.mod_modEq _ _).symm
    refine (ih.add hp).trans ?_
    unfold pack counts
    simp only [sum_range_succ, add_mul, sum_add_distrib]
    rfl
theorem pack_lt {B : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (h : ∀ j, f j < B) (n : ℕ) :
    pack B f n < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ,← pack,pow_succ]
    have h1 := Nat.mul_le_mul_right (B^n) (show f n + 1 ≤ B from h n)
    nlinarith
theorem aligned {T g W : ℕ} (hg : 0 < g) (k : ℕ) :
    classSum T g W g % 2^(g*k) = classSum (T % 2^(g*k)) g W g := by
  have hval (v : ℕ) (j : ℕ) : counts v g W g j < 2^g :=
    (counts_le ..).trans_lt (Nat.lt_two_pow_self)
  have h := groups_mod (T := T) (W := W) hg k g
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (pack_lt (by positivity) _ (hval T) _), ← pow_mul] at h
  rw [h]
  set U := T % 2^(g*k) with hU
  have hz {r j : ℕ} (hj : k ≤ j) : digit U g W r j = 0 := by
    have hle := Nat.mul_le_mul_left g hj
    simp [digit,hU,Nat.testBit_mod_two_pow,show ¬g*j+r < g*k by omega]
  have same {r j : ℕ} (hr : r < g) (hj : j < k) : digit U g W r j = digit T g W r j := by
    have hle := Nat.mul_le_mul_left g (show j+1 ≤ k from hj)
    rw [Nat.mul_succ] at hle
    simp [digit,hU,Nat.testBit_mod_two_pow,show g*j+r < g*k by omega]
  have hp : pack (2^g) (counts T g W g) k = pack (2^g) (counts U g W g) k := by
    apply sum_congr rfl
    intro j hj
    congr 1
    apply sum_congr rfl
    intro r hr
    exact (same (mem_range.mp hr) (mem_range.mp hj)).symm
  rw [hp]
  set L := max k (classSum U g W g+1) with hL
  have hh := groups_mod (T := U) (W := W) hg L g
  have hb : classSum U g W g < (2^g)^L := by
    have h2 : 2 ≤ 2^g := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : g ≠ 0)
    exact (show classSum U g W g < L by omega).trans
      ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left h2 L))
  unfold Nat.ModEq at hh
  rw [Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt (pack_lt (by positivity) _ (hval U) _)] at hh
  rw [hh,show L = k+(L-k) by omega]
  unfold pack
  rw [sum_range_add]
  simp [counts,hz]
def tiny (z : ℕ) := Nat.mod (Nat.shiftRight 5266721624626081916652898579601397356032429460333936579656 (Nat.mul 3 z)) 8
theorem tiny_ok : ∀ z < 64, tiny z = cntBits z 6 := by decide +kernel
def grouped (D T t g : ℕ) :=
  let o := Nat.mul g (Nat.div t g)
  Nat.add (Nat.mod D (Nat.pow 2 o))
    (tiny (Nat.mod (Nat.shiftRight T o) (Nat.pow 2 (Nat.mod t g))))
theorem grouped_ok {T t g W M : ℕ} (hg : 0 < g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M]) (ht : t ≤ g*2^W) :
    grouped (classSum T g W g) T t g ≡ classSum (T % 2^t) g W g [MOD M] := by
  let o := g*(t/g)
  let r := t%g
  have he : o+r=t := Nat.div_add_mod t g
  have hr : r < g := Nat.mod_lt t hg
  have hol : o ≤ t := by omega
  have hh := H2Query.cnt_split (T := T) (C := r) (N1 := g*2^W) (N2 := g*2^W)
    (N3 := 6) hol (by omega) ht (by omega) (by omega)
  rw [show t-o=r by omega,Nat.mod_mod] at hh
  have hsmall : (T >>> o)%2^r < 64 := (Nat.mod_lt _ (by positivity)).trans_le
    (show 2^r ≤ 2^6 from Nat.pow_le_pow_right (by decide) (by omega))
  change (classSum T g W g % 2^(g*(t/g)) + tiny ((T >>> o)%2^r)) ≡ _ [MOD M]
  rw [aligned hg, tiny_ok _ hsmall]
  have h := classSum_count (s := T%2^t) (W := W) hg hm
  rw [hh] at h
  exact ((classSum_count (s := T%2^o) (W := W) hg hm).add_right _).trans h.symm
end H2Grouped
end

section
open Finset H2Glue H2EasyI
namespace H2SparseSum
noncomputable def sumTop (f : ℕ → ℕ) (a fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih m =>
    Bool.rec (Nat.add (f (Nat.add a (Nat.log2 m))) (ih (Nat.mod m (Nat.pow 2 (Nat.log2 m)))))
      0 (Nat.beq m 0)) fuel
theorem sumTop_spec (f : ℕ → ℕ) (a n m : ℕ) (hm : m < 2^n) :
    sumTop f a n m = ∑ j ∈ (range n).filter (m.testBit ·), f (a+j) := by
  induction n generalizing m with
  | zero => simp [sumTop]
  | succ n ih =>
    by_cases h0 : m=0
    · simp [h0,sumTop]
    · let h := Nat.log2 m
      have h1 : 2^h ≤ m := Nat.log2_self_le h0
      have h2 : m < 2^(h+1) := Nat.lt_log2_self
      have h3 : h ≤ n := by
        by_contra! hn
        exact hm.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans h1)
      have hh : m.testBit h = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h1 h2
      let v := m % 2^h
      have hv : v < 2^h := Nat.mod_lt _ (by positivity)
      have he : (range (n+1)).filter (m.testBit ·) = insert h ((range n).filter (v.testBit ·)) := by
        ext j
        simp only [mem_filter,mem_insert,mem_range,v,Nat.testBit_mod_two_pow,
          Bool.and_eq_true,decide_eq_true_eq]
        by_cases hj : j = h
        · simp [hj, hh, Nat.lt_succ_of_le h3]
        · by_cases hlt : j < h
          · simp [hj,hlt,show j<n by omega,show j<n+1 by omega]
          · have z : m.testBit j = false := Nat.testBit_lt_two_pow
                (h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hj,hlt,z]
      rw [he,sum_insert (by simp [v,Nat.testBit_mod_two_pow])]
      change Bool.rec (motive := fun _ => ℕ) _ _ (Nat.beq m 0) = _
      have hne : Nat.beq m 0 = false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
      rw [hne]
      exact congrArg (fun c => f (a+h)+c) (ih v (hv.trans_le (Nat.pow_le_pow_right (by decide) h3)))
noncomputable def interval (B a b : ℕ) (f : ℕ → ℕ) :=
  sumTop f a (Nat.sub b a) (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a)))
theorem interval_ok (B a b : ℕ) (f : ℕ → ℕ) :
    interval B a b f = lsum f (ivalA B a b) := by
  change sumTop f a (b-a) ((B >>> a) % 2^(b-a)) = _
  rw [sumTop_spec _ _ _ _ (Nat.mod_lt _ (by positivity))]
  have he := sum_ival (B := B) (a := a) (b := b) (le_of_lt Nat.lt_log2_self)
    (s := H2MiddleRange.bits B a b) (fun n => by simp [H2MiddleRange.bits,and_assoc]) f
  change _ = lsum f (ival B a b ((b-a).log2+1))
  rw [← he]
  apply sum_bij (fun j _ => a+j)
  · intro j hj
    simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_shiftRight] at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,hj.2.2⟩
  · intro i hi j hj h; omega
  · intro n hn
    obtain ⟨hn,hbit⟩ := mem_filter.mp hn
    obtain ⟨hna,hnb⟩ := mem_Ico.mp hn
    refine ⟨n-a,?_,by omega⟩
    simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_shiftRight,Nat.add_sub_of_le hna]
    exact ⟨by omega,by omega,hbit⟩
  · intro _ _; rfl
end H2SparseSum
end

section
open H2Pop H2Grouped H2MiddleRange H2MiddleTotal H2MiddlePrune H2Seg H2Demo H2Glue H2EasyI H2MiddleSweep
namespace H2GroupedMiddle
def sumClasses (T g W : ℕ) : ℕ := Nat.rec 0 (fun r a => Nat.add a (classPart T g W r)) g
theorem sumClasses_eq (T g W : ℕ) : sumClasses T g W = classSum T g W g := by
  have h (n : ℕ) : Nat.rec 0 (fun r a => Nat.add a (classPart T g W r)) n = classSum T g W n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun a => Nat.add a (classPart T g W n)) ih
  exact h g
noncomputable def evalPiece (T D B w a b A S g V : ℕ) :=
  let u := cut w a b (Nat.add A S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCount B a u g V) (grouped D T S g))
    (H2SparseSum.interval B u v (fun n => grouped D T (Nat.sub (Nat.div (Nat.add (Nat.div w n) 1) 2) A) g))
theorem evalPiece_ok {T B w a b A S g W V M : ℕ}
    (hg : 0 < g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M]) (hS : S ≤ g*2^W) (ha : 0 < a) :
    evalPiece T (sumClasses T g W) B w a b A S g V ≡ piece T B w a b A S g W V [MOD M] := by
  unfold evalPiece piece
  simp only [sumClasses_eq, H2SparseSum.interval_ok]
  apply Nat.ModEq.add
  · exact (grouped_ok hg h6 hm hS).mul_left _
  · apply H2P2.lsum_modEq
    intro n hn
    obtain ⟨hlo,hhi,_⟩ := ivalA_spec.2 n |>.mp hn
    have hnb : n < b := by
      unfold cut at hlo hhi
      omega
    have han : a ≤ n := (le_max_left ..).trans hlo
    have he := (before (w := w) (t := A+S) han hnb (by omega)).not.mp (not_lt.mpr hlo)
    exact grouped_ok hg h6 hm (by omega : target w n - A ≤ g*2^W)
noncomputable def evalSweep (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let mask' := nextR mask y p
        let ds := sumClasses t g W
        let get := fun sg => evalPiece t ds (Nat.land sg mask') (Nat.div x p) (Nat.add (Nat.div y p) 1)
          (Nat.add y 1) A S g V
        Int.add (if 17 ≤ p then Int.sub (Int.ofNat (get P)) (Int.ofNat (get N)) else 0)
          (ih (clr A t p (depthOf S p) S) mask')) ps T R
theorem evalSweep_ok {x y A S g W V P N M : ℕ} (hg : 0 < g) (h6 : g ≤ 6)
    (hm : 2^g ≡ 1 [MOD M]) (hS : S ≤ g*2^W) (ps : List ℕ) (T R : ℕ) :
    evalSweep x y A S g W V P N ps T R ≡ fastSweep x y A S g W V P N ps T R [ZMOD M] := by
  induction ps generalizing T R with
  | nil => rfl
  | cons p ps ih =>
    simp only [evalSweep,fastSweep]
    split
    · rfl
    · apply Int.ModEq.add
      · split
        · apply Int.ModEq.sub <;> exact Int.natCast_modEq_iff.mpr (evalPiece_ok hg h6 hm hS (Nat.zero_lt_succ _))
        · rfl
      · exact ih _ _
noncomputable def runG (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (evalSweep x y a S g W V P N ps (Nat.sub (Nat.pow 2 S) 1) R) (ih (Nat.add a S))) n A
end H2GroupedMiddle
end

section
open H2Pop H2Grouped H2MiddleRange H2MiddleTotal H2MiddlePrune H2Seg H2Demo H2Glue H2EasyI
open H2MiddleSweep H2Masks H2GroupedMiddle H2FastLog
namespace H2FastMid
def periodicF (step : ℕ) (d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun k b => Nat.lor b (Nat.shiftLeft b (Nat.mul step (Nat.pow 2 k)))) d
theorem periodicF_fun : periodicF = periodic := by
  funext step d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show periodicF step (d+1) = Nat.lor (periodicF step d)
      (Nat.shiftLeft (periodicF step d) (Nat.mul step (Nat.pow 2 d))) from rfl, ih, periodic]
def cpatF (p depth len : ℕ) : ℕ := Nat.xor (periodicF p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem cpatF_fun : cpatF = cpat := by
  funext p depth len; simp only [cpatF, periodicF_fun]; rfl
def depthF (S p : ℕ) : ℕ := Nat.add (flog (Nat.div (Nat.add S p) p)) 1
theorem depthF_fun : depthF = depthOf := by
  funext S p; simp only [depthF, flog_fun]; rfl
def depthCF (N m : ℕ) : ℕ := Nat.add (flog (Nat.div N m)) 1
theorem depthCF_fun : depthCF = depthC := by
  funext N m; simp only [depthCF, flog_fun]; rfl
def clrF (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpatF p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem clrF_fun : clrF = clr := by
  funext A s p depth S; simp only [clrF, cpatF_fun]; rfl
def nextRF (R y p : ℕ) := Nat.land R (cpatF p (depthCF (Nat.add y 1) p) (Nat.add y 1))
theorem nextRF_fun : nextRF = nextR := by
  funext R y p; simp only [nextRF, cpatF_fun, depthCF_fun]; rfl
def classPartF (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (periodicF g W) r)) r
theorem classPartF_fun : classPartF = classPart := by
  funext s g W r; simp only [classPartF, periodicF_fun]; rfl
def sumClassesF (T g W : ℕ) : ℕ := Nat.rec 0 (fun r a => Nat.add a (classPartF T g W r)) g
theorem sumClassesF_fun : sumClassesF = sumClasses := by
  funext T g W; simp only [sumClassesF, classPartF_fun]; rfl
def cutCountF (B a b g W : ℕ) :=
  sumClassesF (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) g W
theorem cutCountF_fun : cutCountF = cutCount := by
  funext B a b g W; simp only [cutCountF, sumClassesF_fun, cutCount]; exact sumClasses_eq ..
noncomputable def sumTopF (f : ℕ → ℕ) (a fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih m =>
    Bool.rec (Nat.add (f (Nat.add a (flog m))) (ih (Nat.mod m (Nat.pow 2 (flog m)))))
      0 (Nat.beq m 0)) fuel
theorem sumTopF_fun : sumTopF = H2SparseSum.sumTop := by
  funext f a fuel; simp only [sumTopF, flog_fun]; rfl
noncomputable def intervalF (B a b : ℕ) (f : ℕ → ℕ) :=
  sumTopF f a (Nat.sub b a) (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a)))
theorem intervalF_fun : intervalF = H2SparseSum.interval := by
  funext B a b f; simp only [intervalF, sumTopF_fun]; rfl
noncomputable def evalPieceF (T D B w a b A S g V : ℕ) :=
  let u := cut w a b (Nat.add A S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCountF B a u g V) (grouped D T S g))
    (intervalF B u v (fun n => grouped D T (Nat.sub (Nat.div (Nat.add (Nat.div w n) 1) 2) A) g))
theorem evalPieceF_fun : evalPieceF = evalPiece := by
  funext T D B w a b A S g V; simp only [evalPieceF, cutCountF_fun, intervalF_fun]; rfl
noncomputable def evalSweepF (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let mask' := nextRF mask y p
        let ds := sumClassesF t g W
        let get := fun sg => evalPieceF t ds (Nat.land sg mask') (Nat.div x p) (Nat.add (Nat.div y p) 1)
          (Nat.add y 1) A S g V
        Int.add (if 17 ≤ p then Int.sub (Int.ofNat (get P)) (Int.ofNat (get N)) else 0)
          (ih (clrF A t p (depthF S p) S) mask')) ps T R
theorem evalSweepF_fun : evalSweepF = evalSweep := by
  funext x y A S g W V P N ps T R
  simp only [evalSweepF, nextRF_fun, sumClassesF_fun, evalPieceF_fun, clrF_fun, depthF_fun]; rfl
noncomputable def runGF (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (evalSweepF x y a S g W V P N ps (Nat.sub (Nat.pow 2 S) 1) R) (ih (Nat.add a S))) n A
theorem runGF_eq (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) :
    runGF x y g V S W P N R ps n A = runG x y g V S W P N R ps n A := by
  simp only [runGF, evalSweepF_fun]; rfl
end H2FastMid
end

section
open H2Pop H2Grouped H2MiddleRange H2MiddleTotal H2MiddlePrune H2Seg H2Demo H2Glue H2EasyI
open H2MiddleSweep H2Masks H2GroupedMiddle H2FastLog H2FastMid
namespace H2FastMidE
noncomputable def ivalE (B a b : ℕ) (f : ℕ → ℕ) :=
  lsum f (ival B a b (Nat.add (flog (Nat.sub b a)) 1))
theorem ivalE_fun : ivalE = intervalF := by
  funext B a b f
  rw [intervalF_fun, H2SparseSum.interval_ok]
  simp only [ivalE, ivalA, flog_fun]
noncomputable def evalPieceE (T D B w a b A S g V : ℕ) :=
  let u := cut w a b (Nat.add A S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCountF B a u g V) (grouped D T S g))
    (ivalE B u v (fun n => grouped D T (Nat.sub (Nat.div (Nat.add (Nat.div w n) 1) 2) A) g))
theorem evalPieceE_fun : evalPieceE = evalPieceF := by
  funext T D B w a b A S g V; simp only [evalPieceE, evalPieceF, ivalE_fun]
noncomputable def evalSweepE (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let mask' := nextRF mask y p
        let ds := sumClassesF t g W
        let get := fun sg => evalPieceE t ds (Nat.land sg mask') (Nat.div x p) (Nat.add (Nat.div y p) 1)
          (Nat.add y 1) A S g V
        Int.add (if 17 ≤ p then Int.sub (Int.ofNat (get P)) (Int.ofNat (get N)) else 0)
          (ih (clrF A t p (depthF S p) S) mask')) ps T R
theorem evalSweepE_fun : evalSweepE = evalSweepF := by
  funext x y A S g W V P N ps T R; simp only [evalSweepE, evalSweepF, evalPieceE_fun]
noncomputable def runGE (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (evalSweepE x y a S g W V P N ps (Nat.sub (Nat.pow 2 S) 1) R) (ih (Nat.add a S))) n A
theorem runGE_eq (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) :
    runGE x y g V S W P N R ps n A = runGF x y g V S W P N R ps n A := by
  simp only [runGE, runGF, evalSweepE_fun]
end H2FastMidE
end

section
open H2GroupedMiddle H2FastMid H2MidLit1
namespace H2Mid1
theorem runG_ok (S W n A : ℕ) (hS : S ≤ 6*2^W) :
    runG 11092009835083 22301 6 13 S W PL NL RL ML n A ≡ runL 6 13 S W n A [ZMOD 9] := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add _ _ ≡ Int.add _ _ [ZMOD 9]
    exact Int.ModEq.add (evalSweep_ok (by decide) (by decide) (by decide) hS ML _ RL) (ih _)
theorem nextF {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 6*2^W)
    (he : runGF 11092009835083 22301 6 13 S W PL NL RL ML n a % 9 = c)
    (hq : Q a b) (hd : (b+c)%9 = d) : Q (a+n*S) d := by
  rw [runGF_eq] at he
  exact next hc (Eq.trans (runG_ok S W n a hc).symm he) hq hd
end H2Mid1
end

section
namespace H2Mid1
theorem advance (a S W n : ℕ) (b c d : ℤ) (h : Q a b)
    (hc : S ≤ 6*2^W := by decide)
    (he : H2FastMidE.runGE 11092009835083 22301 6 13 S W H2MidLit1.PL H2MidLit1.NL H2MidLit1.RL H2MidLit1.ML n a % 9 = c := by set_option maxRecDepth 200000 in decide +kernel)
    (hd : (b+c)%9 = d := by decide) : Q (a+n*S) d :=
  nextF hc ((H2FastMidE.runGE_eq 11092009835083 22301 6 13 S W H2MidLit1.PL H2MidLit1.NL H2MidLit1.RL H2MidLit1.ML n a) ▸ he) h hd
abbrev q16384 : Q 16384 7 := advance 0 16384 12 1 0 7 7 q0
abbrev q32768 : Q 32768 3 := advance 16384 16384 12 1 7 5 3 q16384
abbrev q49152 : Q 49152 0 := advance 32768 16384 12 1 3 6 0 q32768
abbrev q65536 : Q 65536 6 := advance 49152 16384 12 1 0 6 6 q49152
abbrev q81920 : Q 81920 3 := advance 65536 16384 12 1 6 6 3 q65536
abbrev q98304 : Q 98304 5 := advance 81920 16384 12 1 3 2 5 q81920
abbrev q114688 : Q 114688 5 := advance 98304 16384 12 1 5 0 5 q98304
abbrev q131072 : Q 131072 4 := advance 114688 16384 12 1 5 8 4 q114688
abbrev q147456 : Q 147456 0 := advance 131072 16384 12 1 4 5 0 q131072
abbrev q163840 : Q 163840 8 := advance 147456 16384 12 1 0 8 8 q147456
abbrev q180224 : Q 180224 2 := advance 163840 16384 12 1 8 3 2 q163840
abbrev q196608 : Q 196608 3 := advance 180224 16384 12 1 2 1 3 q180224
abbrev q212992 : Q 212992 8 := advance 196608 16384 12 1 3 5 8 q196608
abbrev q229376 : Q 229376 6 := advance 212992 16384 12 1 8 7 6 q212992
abbrev q245760 : Q 245760 4 := advance 229376 16384 12 1 6 7 4 q229376
abbrev q262144 : Q 262144 0 := advance 245760 16384 12 1 4 5 0 q245760
abbrev q278528 : Q 278528 0 := advance 262144 16384 12 1 0 0 0 q262144
abbrev q294912 : Q 294912 7 := advance 278528 16384 12 1 0 7 7 q278528
abbrev q311296 : Q 311296 4 := advance 294912 16384 12 1 7 6 4 q294912
abbrev q327680 : Q 327680 5 := advance 311296 16384 12 1 4 1 5 q311296
abbrev q344064 : Q 344064 6 := advance 327680 16384 12 1 5 1 6 q327680
abbrev q360448 : Q 360448 5 := advance 344064 16384 12 1 6 8 5 q344064
abbrev q376832 : Q 376832 8 := advance 360448 16384 12 1 5 3 8 q360448
abbrev q393216 : Q 393216 7 := advance 376832 16384 12 1 8 8 7 q376832
abbrev q409600 : Q 409600 6 := advance 393216 16384 12 1 7 8 6 q393216
abbrev q425984 : Q 425984 1 := advance 409600 16384 12 1 6 4 1 q409600
abbrev q442368 : Q 442368 0 := advance 425984 16384 12 1 1 8 0 q425984
abbrev q458752 : Q 458752 8 := advance 442368 16384 12 1 0 8 8 q442368
abbrev q475136 : Q 475136 1 := advance 458752 16384 12 1 8 2 1 q458752
abbrev q491520 : Q 491520 7 := advance 475136 16384 12 1 1 6 7 q475136
abbrev q507904 : Q 507904 2 := advance 491520 16384 12 1 7 4 2 q491520
abbrev q524288 : Q 524288 1 := advance 507904 16384 12 1 2 8 1 q507904
abbrev q540672 : Q 540672 0 := advance 524288 16384 12 1 1 8 0 q524288
abbrev q557056 : Q 557056 7 := advance 540672 16384 12 1 0 7 7 q540672
abbrev q573440 : Q 573440 7 := advance 557056 16384 12 1 7 0 7 q557056
abbrev q589824 : Q 589824 4 := advance 573440 16384 12 1 7 6 4 q573440
abbrev q606208 : Q 606208 7 := advance 589824 16384 12 1 4 3 7 q589824
abbrev q622592 : Q 622592 8 := advance 606208 16384 12 1 7 1 8 q606208
abbrev q638976 : Q 638976 7 := advance 622592 16384 12 1 8 8 7 q622592
abbrev q655360 : Q 655360 3 := advance 638976 16384 12 1 7 5 3 q638976
abbrev q671744 : Q 671744 5 := advance 655360 16384 12 1 3 2 5 q655360
abbrev q688128 : Q 688128 2 := advance 671744 16384 12 1 5 6 2 q671744
abbrev q704512 : Q 704512 5 := advance 688128 16384 12 1 2 3 5 q688128
abbrev q720896 : Q 720896 4 := advance 704512 16384 12 1 5 8 4 q704512
abbrev q737280 : Q 737280 0 := advance 720896 16384 12 1 4 5 0 q720896
abbrev q753664 : Q 753664 4 := advance 737280 16384 12 1 0 4 4 q737280
abbrev q770048 : Q 770048 4 := advance 753664 16384 12 1 4 0 4 q753664
abbrev q786432 : Q 786432 3 := advance 770048 16384 12 1 4 8 3 q770048
abbrev q802816 : Q 802816 7 := advance 786432 16384 12 1 3 4 7 q786432
abbrev q819200 : Q 819200 2 := advance 802816 16384 12 1 7 4 2 q802816
abbrev q835584 : Q 835584 8 := advance 819200 16384 12 1 2 6 8 q819200
abbrev q851968 : Q 851968 0 := advance 835584 16384 12 1 8 1 0 q835584
abbrev q868352 : Q 868352 0 := advance 851968 16384 12 1 0 0 0 q851968
abbrev q884736 : Q 884736 5 := advance 868352 16384 12 1 0 5 5 q868352
abbrev q901120 : Q 901120 3 := advance 884736 16384 12 1 5 7 3 q884736
abbrev q917504 : Q 917504 2 := advance 901120 16384 12 1 3 8 2 q901120
abbrev q933888 : Q 933888 7 := advance 917504 16384 12 1 2 5 7 q917504
abbrev q950272 : Q 950272 3 := advance 933888 16384 12 1 7 5 3 q933888
abbrev q966656 : Q 966656 3 := advance 950272 16384 12 1 3 0 3 q950272
abbrev q983040 : Q 983040 6 := advance 966656 16384 12 1 3 3 6 q966656
abbrev q999424 : Q 999424 1 := advance 983040 16384 12 1 6 4 1 q983040
abbrev q1015808 : Q 1015808 6 := advance 999424 16384 12 1 1 5 6 q999424
abbrev q1032192 : Q 1032192 6 := advance 1015808 16384 12 1 6 0 6 q1015808
abbrev q1048576 : Q 1048576 2 := advance 1032192 16384 12 1 6 5 2 q1032192
abbrev q1114112 : Q 1114112 6 := advance 1048576 65536 14 1 2 4 6 q1048576
abbrev q1179648 : Q 1179648 0 := advance 1114112 65536 14 1 6 3 0 q1114112
abbrev q1245184 : Q 1245184 6 := advance 1179648 65536 14 1 0 6 6 q1179648
abbrev q1310720 : Q 1310720 7 := advance 1245184 65536 14 1 6 1 7 q1245184
abbrev q1376256 : Q 1376256 0 := advance 1310720 65536 14 1 7 2 0 q1310720
abbrev q1441792 : Q 1441792 4 := advance 1376256 65536 14 1 0 4 4 q1376256
abbrev q1507328 : Q 1507328 6 := advance 1441792 65536 14 1 4 2 6 q1441792
abbrev q1572864 : Q 1572864 8 := advance 1507328 65536 14 1 6 2 8 q1507328
abbrev q1638400 : Q 1638400 6 := advance 1572864 65536 14 1 8 7 6 q1572864
abbrev q1703936 : Q 1703936 7 := advance 1638400 65536 14 1 6 1 7 q1638400
abbrev q1769472 : Q 1769472 7 := advance 1703936 65536 14 1 7 0 7 q1703936
abbrev q1835008 : Q 1835008 4 := advance 1769472 65536 14 1 7 6 4 q1769472
abbrev q1900544 : Q 1900544 0 := advance 1835008 65536 14 1 4 5 0 q1835008
abbrev q1966080 : Q 1966080 4 := advance 1900544 65536 14 1 0 4 4 q1900544
abbrev q2031616 : Q 2031616 8 := advance 1966080 65536 14 1 4 4 8 q1966080
abbrev q2097152 : Q 2097152 5 := advance 2031616 65536 14 1 8 6 5 q2031616
abbrev q2162688 : Q 2162688 4 := advance 2097152 65536 14 1 5 8 4 q2097152
abbrev q2228224 : Q 2228224 1 := advance 2162688 65536 14 1 4 6 1 q2162688
abbrev q2293760 : Q 2293760 2 := advance 2228224 65536 14 1 1 1 2 q2228224
abbrev q2359296 : Q 2359296 2 := advance 2293760 65536 14 1 2 0 2 q2293760
abbrev q2424832 : Q 2424832 6 := advance 2359296 65536 14 1 2 4 6 q2359296
abbrev q2490368 : Q 2490368 6 := advance 2424832 65536 14 1 6 0 6 q2424832
abbrev q2555904 : Q 2555904 7 := advance 2490368 65536 14 1 6 1 7 q2490368
abbrev q2621440 : Q 2621440 6 := advance 2555904 65536 14 1 7 8 6 q2555904
abbrev q2686976 : Q 2686976 7 := advance 2621440 65536 14 1 6 1 7 q2621440
abbrev q2752512 : Q 2752512 2 := advance 2686976 65536 14 1 7 4 2 q2686976
abbrev q2818048 : Q 2818048 4 := advance 2752512 65536 14 1 2 2 4 q2752512
abbrev q2883584 : Q 2883584 1 := advance 2818048 65536 14 1 4 6 1 q2818048
abbrev q2949120 : Q 2949120 2 := advance 2883584 65536 14 1 1 1 2 q2883584
abbrev q3014656 : Q 3014656 2 := advance 2949120 65536 14 1 2 0 2 q2949120
abbrev q3080192 : Q 3080192 1 := advance 3014656 65536 14 1 2 8 1 q3014656
abbrev q3145728 : Q 3145728 4 := advance 3080192 65536 14 1 1 3 4 q3080192
abbrev q3211264 : Q 3211264 4 := advance 3145728 65536 14 1 4 0 4 q3145728
abbrev q3276800 : Q 3276800 4 := advance 3211264 65536 14 1 4 0 4 q3211264
abbrev q3342336 : Q 3342336 2 := advance 3276800 65536 14 1 4 7 2 q3276800
abbrev q3407872 : Q 3407872 6 := advance 3342336 65536 14 1 2 4 6 q3342336
abbrev q3473408 : Q 3473408 3 := advance 3407872 65536 14 1 6 6 3 q3407872
abbrev q3538944 : Q 3538944 6 := advance 3473408 65536 14 1 3 3 6 q3473408
abbrev q3604480 : Q 3604480 2 := advance 3538944 65536 14 1 6 5 2 q3538944
abbrev q3670016 : Q 3670016 0 := advance 3604480 65536 14 1 2 7 0 q3604480
abbrev q3735552 : Q 3735552 6 := advance 3670016 65536 14 1 0 6 6 q3670016
abbrev q3801088 : Q 3801088 3 := advance 3735552 65536 14 1 6 6 3 q3735552
abbrev q3866624 : Q 3866624 1 := advance 3801088 65536 14 1 3 7 1 q3801088
abbrev q3932160 : Q 3932160 8 := advance 3866624 65536 14 1 1 7 8 q3866624
abbrev q3997696 : Q 3997696 6 := advance 3932160 65536 14 1 8 7 6 q3932160
abbrev q4063232 : Q 4063232 1 := advance 3997696 65536 14 1 6 4 1 q3997696
abbrev q4128768 : Q 4128768 1 := advance 4063232 65536 14 1 1 0 1 q4063232
abbrev q4194304 : Q 4194304 0 := advance 4128768 65536 14 1 1 8 0 q4128768
abbrev q4259840 : Q 4259840 4 := advance 4194304 65536 14 1 0 4 4 q4194304
abbrev q4325376 : Q 4325376 0 := advance 4259840 65536 14 1 4 5 0 q4259840
abbrev q4390912 : Q 4390912 7 := advance 4325376 65536 14 1 0 7 7 q4325376
abbrev q4456448 : Q 4456448 6 := advance 4390912 65536 14 1 7 8 6 q4390912
abbrev q4521984 : Q 4521984 6 := advance 4456448 65536 14 1 6 0 6 q4456448
abbrev q4587520 : Q 4587520 8 := advance 4521984 65536 14 1 6 2 8 q4521984
abbrev q4653056 : Q 4653056 6 := advance 4587520 65536 14 1 8 7 6 q4587520
abbrev q4718592 : Q 4718592 0 := advance 4653056 65536 14 1 6 3 0 q4653056
abbrev q4784128 : Q 4784128 7 := advance 4718592 65536 14 1 0 7 7 q4718592
abbrev q4849664 : Q 4849664 6 := advance 4784128 65536 14 1 7 8 6 q4784128
abbrev q4915200 : Q 4915200 2 := advance 4849664 65536 14 1 6 5 2 q4849664
abbrev q4980736 : Q 4980736 6 := advance 4915200 65536 14 1 2 4 6 q4915200
abbrev q5046272 : Q 5046272 4 := advance 4980736 65536 14 1 6 7 4 q4980736
abbrev q5111808 : Q 5111808 2 := advance 5046272 65536 14 1 4 7 2 q5046272
abbrev q5177344 : Q 5177344 4 := advance 5111808 65536 14 1 2 2 4 q5111808
abbrev q5242880 : Q 5242880 2 := advance 5177344 65536 14 1 4 7 2 q5177344
abbrev q5308416 : Q 5308416 7 := advance 5242880 65536 14 1 2 5 7 q5242880
abbrev q5373952 : Q 5373952 1 := advance 5308416 65536 14 1 7 3 1 q5308416
abbrev q5439488 : Q 5439488 4 := advance 5373952 65536 14 1 1 3 4 q5373952
abbrev q5505024 : Q 5505024 6 := advance 5439488 65536 14 1 4 2 6 q5439488
abbrev q5570560 : Q 5570560 3 := advance 5505024 65536 14 1 6 6 3 q5505024
abbrev q5636096 : Q 5636096 5 := advance 5570560 65536 14 1 3 2 5 q5570560
abbrev q5701632 : Q 5701632 0 := advance 5636096 65536 14 1 5 4 0 q5636096
abbrev q5767168 : Q 5767168 7 := advance 5701632 65536 14 1 0 7 7 q5701632
abbrev q5832704 : Q 5832704 4 := advance 5767168 65536 14 1 7 6 4 q5767168
abbrev q5898240 : Q 5898240 8 := advance 5832704 65536 14 1 4 4 8 q5832704
abbrev q5963776 : Q 5963776 6 := advance 5898240 65536 14 1 8 7 6 q5898240
abbrev q6029312 : Q 6029312 2 := advance 5963776 65536 14 1 6 5 2 q5963776
abbrev q6094848 : Q 6094848 8 := advance 6029312 65536 14 1 2 6 8 q6029312
abbrev q6160384 : Q 6160384 5 := advance 6094848 65536 14 1 8 6 5 q6094848
abbrev q6225920 : Q 6225920 4 := advance 6160384 65536 14 1 5 8 4 q6160384
abbrev q6291456 : Q 6291456 5 := advance 6225920 65536 14 1 4 1 5 q6225920
abbrev q6356992 : Q 6356992 2 := advance 6291456 65536 14 1 5 6 2 q6291456
abbrev q6422528 : Q 6422528 0 := advance 6356992 65536 14 1 2 7 0 q6356992
abbrev q6488064 : Q 6488064 7 := advance 6422528 65536 14 1 0 7 7 q6422528
abbrev q6553600 : Q 6553600 7 := advance 6488064 65536 14 1 7 0 7 q6488064
abbrev q6619136 : Q 6619136 4 := advance 6553600 65536 14 1 7 6 4 q6553600
abbrev q6684672 : Q 6684672 1 := advance 6619136 65536 14 1 4 6 1 q6619136
abbrev q6750208 : Q 6750208 7 := advance 6684672 65536 14 1 1 6 7 q6684672
abbrev q6815744 : Q 6815744 5 := advance 6750208 65536 14 1 7 7 5 q6750208
abbrev q6881280 : Q 6881280 8 := advance 6815744 65536 14 1 5 3 8 q6815744
abbrev q6946816 : Q 6946816 5 := advance 6881280 65536 14 1 8 6 5 q6881280
abbrev q7012352 : Q 7012352 4 := advance 6946816 65536 14 1 5 8 4 q6946816
abbrev q7077888 : Q 7077888 2 := advance 7012352 65536 14 1 4 7 2 q7012352
abbrev q7143424 : Q 7143424 7 := advance 7077888 65536 14 1 2 5 7 q7077888
abbrev q7208960 : Q 7208960 2 := advance 7143424 65536 14 1 7 4 2 q7143424
abbrev q7274496 : Q 7274496 6 := advance 7208960 65536 14 1 2 4 6 q7208960
abbrev q7340032 : Q 7340032 6 := advance 7274496 65536 14 1 6 0 6 q7274496
abbrev q7405568 : Q 7405568 0 := advance 7340032 65536 14 1 6 3 0 q7340032
abbrev q7471104 : Q 7471104 8 := advance 7405568 65536 14 1 0 8 8 q7405568
abbrev q7536640 : Q 7536640 5 := advance 7471104 65536 14 1 8 6 5 q7471104
abbrev q7602176 : Q 7602176 7 := advance 7536640 65536 14 1 5 2 7 q7536640
abbrev q7667712 : Q 7667712 3 := advance 7602176 65536 14 1 7 5 3 q7602176
abbrev q7733248 : Q 7733248 5 := advance 7667712 65536 14 1 3 2 5 q7667712
abbrev q7798784 : Q 7798784 3 := advance 7733248 65536 14 1 5 7 3 q7733248
abbrev q7864320 : Q 7864320 3 := advance 7798784 65536 14 1 3 0 3 q7798784
abbrev q7929856 : Q 7929856 0 := advance 7864320 65536 14 1 3 6 0 q7864320
abbrev q7995392 : Q 7995392 1 := advance 7929856 65536 14 1 0 1 1 q7929856
abbrev q8060928 : Q 8060928 4 := advance 7995392 65536 14 1 1 3 4 q7995392
abbrev q8126464 : Q 8126464 1 := advance 8060928 65536 14 1 4 6 1 q8060928
abbrev q8192000 : Q 8192000 3 := advance 8126464 65536 14 1 1 2 3 q8126464
abbrev q8257536 : Q 8257536 6 := advance 8192000 65536 14 1 3 3 6 q8192000
abbrev q8323072 : Q 8323072 0 := advance 8257536 65536 14 1 6 3 0 q8257536
abbrev q8388608 : Q 8388608 7 := advance 8323072 65536 14 1 0 7 7 q8323072
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
end H2Mid1
end

section
namespace H2Mid1
abbrev q8716288 : Q 8716288 0 := advance 8388608 65536 14 5 7 2 0 q8388608
abbrev q9043968 : Q 9043968 2 := advance 8716288 65536 14 5 0 2 2 q8716288
abbrev q9371648 : Q 9371648 0 := advance 9043968 65536 14 5 2 7 0 q9043968
abbrev q9699328 : Q 9699328 8 := advance 9371648 65536 14 5 0 8 8 q9371648
abbrev q10027008 : Q 10027008 7 := advance 9699328 65536 14 5 8 8 7 q9699328
abbrev q10354688 : Q 10354688 1 := advance 10027008 65536 14 5 7 3 1 q10027008
abbrev q10682368 : Q 10682368 6 := advance 10354688 65536 14 5 1 5 6 q10354688
abbrev q11010048 : Q 11010048 2 := advance 10682368 65536 14 5 6 5 2 q10682368
abbrev q11337728 : Q 11337728 1 := advance 11010048 65536 14 5 2 8 1 q11010048
abbrev q11665408 : Q 11665408 2 := advance 11337728 65536 14 5 1 1 2 q11337728
end H2Mid1
end

section
namespace H2Mid1
abbrev q11993088 : Q 11993088 4 := advance 11665408 65536 14 5 2 2 4 q11665408
abbrev q12320768 : Q 12320768 2 := advance 11993088 65536 14 5 4 7 2 q11993088
abbrev q12648448 : Q 12648448 4 := advance 12320768 65536 14 5 2 2 4 q12320768
abbrev q12976128 : Q 12976128 2 := advance 12648448 65536 14 5 4 7 2 q12648448
abbrev q13303808 : Q 13303808 4 := advance 12976128 65536 14 5 2 2 4 q12976128
abbrev q13631488 : Q 13631488 6 := advance 13303808 65536 14 5 4 2 6 q13303808
abbrev q13959168 : Q 13959168 0 := advance 13631488 65536 14 5 6 3 0 q13631488
abbrev q14286848 : Q 14286848 0 := advance 13959168 65536 14 5 0 0 0 q13959168
abbrev q14614528 : Q 14614528 6 := advance 14286848 65536 14 5 0 6 6 q14286848
abbrev q14942208 : Q 14942208 4 := advance 14614528 65536 14 5 6 7 4 q14614528
abbrev q15269888 : Q 15269888 2 := advance 14942208 65536 14 5 4 7 2 q14942208
abbrev q15597568 : Q 15597568 4 := advance 15269888 65536 14 5 2 2 4 q15269888
end H2Mid1
end

section
namespace H2Mid1
abbrev q15925248 : Q 15925248 8 := advance 15597568 65536 14 5 4 4 8 q15597568
abbrev q16252928 : Q 16252928 1 := advance 15925248 65536 14 5 8 2 1 q15925248
abbrev q16580608 : Q 16580608 8 := advance 16252928 65536 14 5 1 7 8 q16252928
abbrev q16908288 : Q 16908288 3 := advance 16580608 65536 14 5 8 4 3 q16580608
abbrev q17235968 : Q 17235968 0 := advance 16908288 65536 14 5 3 6 0 q16908288
abbrev q17563648 : Q 17563648 0 := advance 17235968 65536 14 5 0 0 0 q17235968
abbrev q17891328 : Q 17891328 7 := advance 17563648 65536 14 5 0 7 7 q17563648
abbrev q18219008 : Q 18219008 2 := advance 17891328 65536 14 5 7 4 2 q17891328
abbrev q18546688 : Q 18546688 5 := advance 18219008 65536 14 5 2 3 5 q18219008
abbrev q18874368 : Q 18874368 5 := advance 18546688 65536 14 5 5 0 5 q18546688
abbrev q19202048 : Q 19202048 5 := advance 18874368 65536 14 5 5 0 5 q18874368
abbrev q19529728 : Q 19529728 8 := advance 19202048 65536 14 5 5 3 8 q19202048
end H2Mid1
end

section
namespace H2Mid1
abbrev q19857408 : Q 19857408 7 := advance 19529728 65536 14 5 8 8 7 q19529728
abbrev q20185088 : Q 20185088 5 := advance 19857408 65536 14 5 7 7 5 q19857408
abbrev q20512768 : Q 20512768 1 := advance 20185088 65536 14 5 5 5 1 q20185088
abbrev q20840448 : Q 20840448 3 := advance 20512768 65536 14 5 1 2 3 q20512768
abbrev q21168128 : Q 21168128 1 := advance 20840448 65536 14 5 3 7 1 q20840448
abbrev q21495808 : Q 21495808 2 := advance 21168128 65536 14 5 1 1 2 q21168128
abbrev q21823488 : Q 21823488 1 := advance 21495808 65536 14 5 2 8 1 q21495808
abbrev q22151168 : Q 22151168 2 := advance 21823488 65536 14 5 1 1 2 q21823488
abbrev q22478848 : Q 22478848 4 := advance 22151168 65536 14 5 2 2 4 q22151168
abbrev q22806528 : Q 22806528 6 := advance 22478848 65536 14 5 4 2 6 q22478848
abbrev q23134208 : Q 23134208 1 := advance 22806528 65536 14 5 6 4 1 q22806528
abbrev q23461888 : Q 23461888 1 := advance 23134208 65536 14 5 1 0 1 q23134208
end H2Mid1
end

section
namespace H2Mid1
abbrev q23789568 : Q 23789568 5 := advance 23461888 65536 14 5 1 4 5 q23461888
abbrev q24117248 : Q 24117248 0 := advance 23789568 65536 14 5 5 4 0 q23789568
abbrev q24444928 : Q 24444928 0 := advance 24117248 65536 14 5 0 0 0 q24117248
abbrev q24772608 : Q 24772608 4 := advance 24444928 65536 14 5 0 4 4 q24444928
abbrev q25100288 : Q 25100288 2 := advance 24772608 65536 14 5 4 7 2 q24772608
abbrev q25427968 : Q 25427968 8 := advance 25100288 65536 14 5 2 6 8 q25100288
abbrev q25755648 : Q 25755648 0 := advance 25427968 65536 14 5 8 1 0 q25427968
abbrev q26083328 : Q 26083328 1 := advance 25755648 65536 14 5 0 1 1 q25755648
abbrev q26411008 : Q 26411008 5 := advance 26083328 65536 14 5 1 4 5 q26083328
abbrev q26738688 : Q 26738688 7 := advance 26411008 65536 14 5 5 2 7 q26411008
abbrev q27066368 : Q 27066368 7 := advance 26738688 65536 14 5 7 0 7 q26738688
abbrev q27394048 : Q 27394048 1 := advance 27066368 65536 14 5 7 3 1 q27066368
end H2Mid1
end

section
namespace H2Mid1
abbrev q27721728 : Q 27721728 7 := advance 27394048 65536 14 5 1 6 7 q27394048
abbrev q28049408 : Q 28049408 3 := advance 27721728 65536 14 5 7 5 3 q27721728
abbrev q28377088 : Q 28377088 5 := advance 28049408 65536 14 5 3 2 5 q28049408
abbrev q28704768 : Q 28704768 0 := advance 28377088 65536 14 5 5 4 0 q28377088
abbrev q29032448 : Q 29032448 6 := advance 28704768 65536 14 5 0 6 6 q28704768
abbrev q29360128 : Q 29360128 4 := advance 29032448 65536 14 5 6 7 4 q29032448
abbrev q29687808 : Q 29687808 4 := advance 29360128 65536 14 5 4 0 4 q29360128
abbrev q30015488 : Q 30015488 7 := advance 29687808 65536 14 5 4 3 7 q29687808
abbrev q30343168 : Q 30343168 8 := advance 30015488 65536 14 5 7 1 8 q30015488
abbrev q30670848 : Q 30670848 1 := advance 30343168 65536 14 5 8 2 1 q30343168
abbrev q30998528 : Q 30998528 1 := advance 30670848 65536 14 5 1 0 1 q30670848
abbrev q31326208 : Q 31326208 3 := advance 30998528 65536 14 5 1 2 3 q30998528
end H2Mid1
end

section
namespace H2Mid1
abbrev q31653888 : Q 31653888 5 := advance 31326208 65536 14 5 3 2 5 q31326208
abbrev q31981568 : Q 31981568 8 := advance 31653888 65536 14 5 5 3 8 q31653888
abbrev q32309248 : Q 32309248 7 := advance 31981568 65536 14 5 8 8 7 q31981568
abbrev q32636928 : Q 32636928 1 := advance 32309248 65536 14 5 7 3 1 q32309248
abbrev q32964608 : Q 32964608 4 := advance 32636928 65536 14 5 1 3 4 q32636928
abbrev q33292288 : Q 33292288 0 := advance 32964608 65536 14 5 4 5 0 q32964608
abbrev q33554432 : Q 33554432 4 := advance 33292288 65536 14 4 0 4 4 q33292288
abbrev q35651584 : Q 35651584 6 := advance 33554432 262144 16 8 4 2 6 q33554432
abbrev q37748736 : Q 37748736 3 := advance 35651584 262144 16 8 6 6 3 q35651584
abbrev q39845888 : Q 39845888 8 := advance 37748736 262144 16 8 3 5 8 q37748736
abbrev q41943040 : Q 41943040 8 := advance 39845888 262144 16 8 8 0 8 q39845888
abbrev q44040192 : Q 44040192 8 := advance 41943040 262144 16 8 8 0 8 q41943040
end H2Mid1
end

section
namespace H2Mid1
abbrev q46137344 : Q 46137344 2 := advance 44040192 262144 16 8 8 3 2 q44040192
abbrev q48234496 : Q 48234496 1 := advance 46137344 262144 16 8 2 8 1 q46137344
abbrev q50331648 : Q 50331648 4 := advance 48234496 262144 16 8 1 3 4 q48234496
abbrev q52428800 : Q 52428800 8 := advance 50331648 262144 16 8 4 4 8 q50331648
abbrev q54525952 : Q 54525952 7 := advance 52428800 262144 16 8 8 8 7 q52428800
abbrev q56623104 : Q 56623104 0 := advance 54525952 262144 16 8 7 2 0 q54525952
abbrev q58720256 : Q 58720256 1 := advance 56623104 262144 16 8 0 1 1 q56623104
abbrev q60817408 : Q 60817408 1 := advance 58720256 262144 16 8 1 0 1 q58720256
abbrev q62914560 : Q 62914560 5 := advance 60817408 262144 16 8 1 4 5 q60817408
abbrev q65011712 : Q 65011712 6 := advance 62914560 262144 16 8 5 1 6 q62914560
abbrev q67108864 : Q 67108864 6 := advance 65011712 262144 16 8 6 0 6 q65011712
abbrev q69206016 : Q 69206016 1 := advance 67108864 262144 16 8 6 4 1 q67108864
end H2Mid1
end

section
namespace H2Mid1
abbrev q71303168 : Q 71303168 2 := advance 69206016 262144 16 8 1 1 2 q69206016
abbrev q73400320 : Q 73400320 0 := advance 71303168 262144 16 8 2 7 0 q71303168
abbrev q75497472 : Q 75497472 6 := advance 73400320 262144 16 8 0 6 6 q73400320
abbrev q77594624 : Q 77594624 5 := advance 75497472 262144 16 8 6 8 5 q75497472
abbrev q79691776 : Q 79691776 0 := advance 77594624 262144 16 8 5 4 0 q77594624
abbrev q81788928 : Q 81788928 4 := advance 79691776 262144 16 8 0 4 4 q79691776
abbrev q83886080 : Q 83886080 7 := advance 81788928 262144 16 8 4 3 7 q81788928
abbrev q85983232 : Q 85983232 2 := advance 83886080 262144 16 8 7 4 2 q83886080
abbrev q88080384 : Q 88080384 8 := advance 85983232 262144 16 8 2 6 8 q85983232
abbrev q90177536 : Q 90177536 4 := advance 88080384 262144 16 8 8 5 4 q88080384
abbrev q92274688 : Q 92274688 3 := advance 90177536 262144 16 8 4 8 3 q90177536
abbrev q94371840 : Q 94371840 3 := advance 92274688 262144 16 8 3 0 3 q92274688
end H2Mid1
end

section
namespace H2Mid1
abbrev q96468992 : Q 96468992 1 := advance 94371840 262144 16 8 3 7 1 q94371840
abbrev q98566144 : Q 98566144 1 := advance 96468992 262144 16 8 1 0 1 q96468992
abbrev q100663296 : Q 100663296 4 := advance 98566144 262144 16 8 1 3 4 q98566144
abbrev q102760448 : Q 102760448 1 := advance 100663296 262144 16 8 4 6 1 q100663296
abbrev q104857600 : Q 104857600 0 := advance 102760448 262144 16 8 1 8 0 q102760448
abbrev q106954752 : Q 106954752 3 := advance 104857600 262144 16 8 0 3 3 q104857600
abbrev q109051904 : Q 109051904 0 := advance 106954752 262144 16 8 3 6 0 q106954752
abbrev q111149056 : Q 111149056 6 := advance 109051904 262144 16 8 0 6 6 q109051904
abbrev q113246208 : Q 113246208 2 := advance 111149056 262144 16 8 6 5 2 q111149056
abbrev q115343360 : Q 115343360 2 := advance 113246208 262144 16 8 2 0 2 q113246208
abbrev q117440512 : Q 117440512 8 := advance 115343360 262144 16 8 2 6 8 q115343360
abbrev q119537664 : Q 119537664 7 := advance 117440512 262144 16 8 8 8 7 q117440512
end H2Mid1
end

section
namespace H2Mid1
abbrev q121634816 : Q 121634816 8 := advance 119537664 262144 16 8 7 1 8 q119537664
abbrev q123731968 : Q 123731968 2 := advance 121634816 262144 16 8 8 3 2 q121634816
abbrev q125829120 : Q 125829120 6 := advance 123731968 262144 16 8 2 4 6 q123731968
abbrev q127926272 : Q 127926272 2 := advance 125829120 262144 16 8 6 5 2 q125829120
abbrev q130023424 : Q 130023424 2 := advance 127926272 262144 16 8 2 0 2 q127926272
abbrev q132120576 : Q 132120576 4 := advance 130023424 262144 16 8 2 2 4 q130023424
abbrev q134217728 : Q 134217728 3 := advance 132120576 262144 16 8 4 8 3 q132120576
abbrev q136314880 : Q 136314880 1 := advance 134217728 262144 16 8 3 7 1 q134217728
abbrev q138412032 : Q 138412032 3 := advance 136314880 262144 16 8 1 2 3 q136314880
abbrev q140509184 : Q 140509184 1 := advance 138412032 262144 16 8 3 7 1 q138412032
abbrev q142606336 : Q 142606336 6 := advance 140509184 262144 16 8 1 5 6 q140509184
abbrev q144703488 : Q 144703488 4 := advance 142606336 262144 16 8 6 7 4 q142606336
end H2Mid1
end

section
namespace H2Mid1
abbrev q146800640 : Q 146800640 1 := advance 144703488 262144 16 8 4 6 1 q144703488
abbrev q148897792 : Q 148897792 6 := advance 146800640 262144 16 8 1 5 6 q146800640
abbrev q150994944 : Q 150994944 4 := advance 148897792 262144 16 8 6 7 4 q148897792
abbrev q153092096 : Q 153092096 6 := advance 150994944 262144 16 8 4 2 6 q150994944
abbrev q155189248 : Q 155189248 4 := advance 153092096 262144 16 8 6 7 4 q153092096
abbrev q157286400 : Q 157286400 0 := advance 155189248 262144 16 8 4 5 0 q155189248
abbrev q159383552 : Q 159383552 3 := advance 157286400 262144 16 8 0 3 3 q157286400
abbrev q161480704 : Q 161480704 3 := advance 159383552 262144 16 8 3 0 3 q159383552
abbrev q163577856 : Q 163577856 6 := advance 161480704 262144 16 8 3 3 6 q161480704
abbrev q165675008 : Q 165675008 5 := advance 163577856 262144 16 8 6 8 5 q163577856
abbrev q167772160 : Q 167772160 6 := advance 165675008 262144 16 8 5 1 6 q165675008
abbrev q169869312 : Q 169869312 0 := advance 167772160 262144 16 8 6 3 0 q167772160
end H2Mid1
end

section
namespace H2Mid1
abbrev q171966464 : Q 171966464 5 := advance 169869312 262144 16 8 0 5 5 q169869312
abbrev q174063616 : Q 174063616 0 := advance 171966464 262144 16 8 5 4 0 q171966464
abbrev q176160768 : Q 176160768 6 := advance 174063616 262144 16 8 0 6 6 q174063616
abbrev q178257920 : Q 178257920 4 := advance 176160768 262144 16 8 6 7 4 q176160768
abbrev q180355072 : Q 180355072 2 := advance 178257920 262144 16 8 4 7 2 q178257920
abbrev q182452224 : Q 182452224 4 := advance 180355072 262144 16 8 2 2 4 q180355072
abbrev q184549376 : Q 184549376 0 := advance 182452224 262144 16 8 4 5 0 q182452224
abbrev q186646528 : Q 186646528 5 := advance 184549376 262144 16 8 0 5 5 q184549376
abbrev q188743680 : Q 188743680 6 := advance 186646528 262144 16 8 5 1 6 q186646528
abbrev q190840832 : Q 190840832 6 := advance 188743680 262144 16 8 6 0 6 q188743680
abbrev q192937984 : Q 192937984 2 := advance 190840832 262144 16 8 6 5 2 q190840832
abbrev q195035136 : Q 195035136 3 := advance 192937984 262144 16 8 2 1 3 q192937984
end H2Mid1
end

section
namespace H2Mid1
abbrev q197132288 : Q 197132288 4 := advance 195035136 262144 16 8 3 1 4 q195035136
abbrev q199229440 : Q 199229440 1 := advance 197132288 262144 16 8 4 6 1 q197132288
abbrev q201326592 : Q 201326592 2 := advance 199229440 262144 16 8 1 1 2 q199229440
abbrev q203423744 : Q 203423744 4 := advance 201326592 262144 16 8 2 2 4 q201326592
abbrev q205520896 : Q 205520896 0 := advance 203423744 262144 16 8 4 5 0 q203423744
abbrev q207618048 : Q 207618048 3 := advance 205520896 262144 16 8 0 3 3 q205520896
abbrev q209715200 : Q 209715200 1 := advance 207618048 262144 16 8 3 7 1 q207618048
abbrev q211812352 : Q 211812352 5 := advance 209715200 262144 16 8 1 4 5 q209715200
abbrev q213909504 : Q 213909504 6 := advance 211812352 262144 16 8 5 1 6 q211812352
abbrev q216006656 : Q 216006656 5 := advance 213909504 262144 16 8 6 8 5 q213909504
abbrev q218103808 : Q 218103808 0 := advance 216006656 262144 16 8 5 4 0 q216006656
abbrev q220200960 : Q 220200960 4 := advance 218103808 262144 16 8 0 4 4 q218103808
end H2Mid1
end

section
namespace H2Mid1
abbrev q222298112 : Q 222298112 2 := advance 220200960 262144 16 8 4 7 2 q220200960
abbrev q224395264 : Q 224395264 7 := advance 222298112 262144 16 8 2 5 7 q222298112
abbrev q226492416 : Q 226492416 2 := advance 224395264 262144 16 8 7 4 2 q224395264
abbrev q228589568 : Q 228589568 1 := advance 226492416 262144 16 8 2 8 1 q226492416
abbrev q230686720 : Q 230686720 3 := advance 228589568 262144 16 8 1 2 3 q228589568
abbrev q232783872 : Q 232783872 8 := advance 230686720 262144 16 8 3 5 8 q230686720
abbrev q234881024 : Q 234881024 4 := advance 232783872 262144 16 8 8 5 4 q232783872
abbrev q236978176 : Q 236978176 0 := advance 234881024 262144 16 8 4 5 0 q234881024
abbrev q239075328 : Q 239075328 8 := advance 236978176 262144 16 8 0 8 8 q236978176
abbrev q241172480 : Q 241172480 5 := advance 239075328 262144 16 8 8 6 5 q239075328
abbrev q243269632 : Q 243269632 1 := advance 241172480 262144 16 8 5 5 1 q241172480
abbrev q245366784 : Q 245366784 1 := advance 243269632 262144 16 8 1 0 1 q243269632
end H2Mid1
end

section
namespace H2Mid1
abbrev q247463936 : Q 247463936 1 := advance 245366784 262144 16 8 1 0 1 q245366784
abbrev q248774656 : Q 248774656 1 := advance 247463936 262144 16 5 1 0 1 q247463936
end H2Mid1
end

section
open Finset
namespace H2Cursor
open H2Glue H2EasyI
noncomputable def dropLT (a : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun p t ih => Bool.rec (p :: t) ih (Nat.blt p a)) l
noncomputable def sumLT (f : ℕ → ℕ) (b : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Bool.rec 0 (Nat.add (f p) ih) (Nat.blt p b)) l
theorem dropLT_eq {a : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) → dropLT a l = l.filter (fun p => a ≤ p) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p t ih =>
    intro h
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
    show Bool.rec (motive := fun _ => List ℕ) (p :: t) (dropLT a t) (Nat.blt p a) = _
    by_cases hpa : p < a
    · rw [Nat.blt_eq.mpr hpa, List.filter_cons, if_neg (by simp; omega)]; exact ih ht
    · rw [Bool.eq_false_iff.mpr (fun h' => hpa (Nat.blt_eq.mp h')), List.filter_cons,
        if_pos (by simp; omega)]
      show p :: t = _
      congr 1
      symm; rw [List.filter_eq_self]; intro q hq; have := hp q hq; simp; omega
theorem sumLT_eq {f : ℕ → ℕ} {b : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) →
    sumLT f b l = ((l.filter (fun p => p < b)).map f).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p t ih =>
    intro h
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
    show Bool.rec (motive := fun _ => ℕ) 0 (Nat.add (f p) (sumLT f b t)) (Nat.blt p b) = _
    by_cases hpb : p < b
    · rw [Nat.blt_eq.mpr hpb, List.filter_cons, if_pos (by simp; omega), List.map_cons, List.sum_cons]
      show f p + sumLT f b t = _
      rw [ih ht]
    · rw [Bool.eq_false_iff.mpr (fun h' => hpb (Nat.blt_eq.mp h')), List.filter_cons,
        if_neg (by simp; omega)]
      have : t.filter (fun q => q < b) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; have := hp q hq; simp; omega
      rw [this]; rfl
noncomputable def loopC (L : List ℕ) (A B : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (levels : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun r _ ih cur a0 =>
      let cur' := Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L) (dropLT (A r) cur) (Nat.ble a0 (A r))
      Nat.add (sumLT (F r) (B r) (dropLT (Nat.add r 1) cur')) (ih cur' (A r))) levels
theorem loopC_eq {L : List ℕ} (hL : L.Pairwise (· < ·)) {A B : ℕ → ℕ} {F : ℕ → ℕ → ℕ} :
    ∀ (levels : List ℕ) (a0 : ℕ), loopC L A B F levels (L.filter (fun p => a0 ≤ p)) a0 =
      (levels.map (fun r => ((L.filter (fun p => max (r + 1) (A r) ≤ p ∧ p < B r)).map (F r)).sum)).sum := by
  intro levels
  induction levels with
  | nil => intro _; rfl
  | cons r t ih =>
    intro a0
    have hcur : Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r)) = L.filter (fun p => A r ≤ p) := by
      cases h : Nat.ble a0 (A r)
      · exact dropLT_eq hL
      · show dropLT (A r) (L.filter (fun p => a0 ≤ p)) = _
        rw [dropLT_eq (hL.filter _), List.filter_filter]
        have := Nat.le_of_ble_eq_true h
        congr 1; funext p; simp; omega
    show Nat.add (sumLT (F r) (B r) (dropLT (Nat.add r 1) (Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r)))))
      (loopC L A B F t (Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r))) (A r)) = _
    rw [hcur, ih, List.map_cons, List.sum_cons]
    show (_ : ℕ) + _ = _ + _
    congr 1
    rw [dropLT_eq (hL.filter _), sumLT_eq ((hL.filter _).filter _), List.filter_filter, List.filter_filter]
    congr 2
    apply List.filter_congr
    intro p _
    simp only [Nat.add_eq]
    by_cases h1 : p < B r <;> by_cases h2 : r + 1 ≤ p <;> by_cases h3 : A r ≤ p <;> simp [h1, h2, h3] <;> omega
noncomputable def stepC (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let T := H2PackedRank.packed (j * 2 ^ d) d g PLe
  let PB := pbits PLy
  ((v.1 + H2PackedRank.atField T g (2 ^ d - 1)) % M,
   (v.2 + loopC PLy (fun r => x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1)
      (fun r => min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))
      (fun r p => v.1 + H2PackedRank.atField T g (tt x r p - j * 2 ^ d - 1))
      (ival PB ra (rb + 1) dd).reverse PLy 0) % M)
theorem lsum_ivalA {PLy : List ℕ} (hnd : PLy.Nodup) {a b : ℕ} (f : ℕ → ℕ) :
    lsum f (ivalA (pbits PLy) a b) = ((PLy.filter (fun p => a ≤ p ∧ p < b)).map f).sum := by
  obtain ⟨h1, h2⟩ := ivalA_spec (B := pbits PLy) (a := a) (b := b)
  rw [lsum_eq, ← List.sum_toFinset f h1, ← List.sum_toFinset f (hnd.filter _)]
  congr 1; ext p
  rw [List.mem_toFinset, List.mem_toFinset, h2, testBit_pbits, List.mem_filter]
  simp only [decide_eq_true_eq]; tauto
theorem stepC_eq {x y d g M dd ra rb : ℕ} {PLe PLy : List ℕ} (hs : PLy.Pairwise (· < ·)) (v : ℕ × ℕ) (j : ℕ) :
    stepC x y d g M dd ra rb PLe PLy v j = stepI x y d g M dd ra rb PLe PLy v j := by
  have hnd : PLy.Nodup := hs.imp (fun h => ne_of_lt h)
  unfold stepC stepI
  dsimp only
  have h0 : PLy.filter (fun p => 0 ≤ p) = PLy := by rw [List.filter_eq_self]; intro p _; simp
  have key := loopC_eq hs (A := fun r => x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1)
    (B := fun r => min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))
    (F := fun r p => v.1 + H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g (tt x r p - j * 2 ^ d - 1))
    (ival (pbits PLy) ra (rb + 1) dd).reverse 0
  rw [h0] at key
  rw [key, List.map_reverse, List.sum_reverse, lsum_eq]
  have hm : ∀ r, lsum (fun p => v.1 + H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g
      (tt x r p - j * 2 ^ d - 1)) (innerL x y (2 ^ d) dd (pbits PLy) j r) =
      ((PLy.filter (fun p => max (r + 1) (x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1) ≤ p ∧
        p < min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))).map (fun p => v.1 +
        H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g (tt x r p - j * 2 ^ d - 1))).sum := by
    intro r; unfold innerL; rw [lsum_ivalA hnd]
  simp only [hm]
noncomputable def stepCK (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let D := Nat.pow 2 d
  let T := H2PackedRank.packed (Nat.mul j D) d g PLe
  let jD := Nat.mul j D
  let c1 := Nat.add (Nat.mul 2 (Nat.mul (Nat.add j 1) D)) 1
  let c0 := Nat.add (Nat.mul 2 jD) 1
  (Nat.mod (Nat.add v.1 (H2PackedRank.atField T g (Nat.sub D 1))) M,
   Nat.mod (Nat.add v.2 (loopC PLy (fun r => Nat.add (Nat.div (Nat.div x r) c1) 1)
      (fun r => min (Nat.add y 1) (Nat.add (Nat.div (Nat.div x r) c0) 1))
      (fun r p => Nat.add v.1 (H2PackedRank.atField T g
        (Nat.sub (Nat.sub (Nat.div (Nat.add (Nat.div (Nat.div x r) p) 1) 2) jD) 1)))
      (ival (pbits PLy) ra (Nat.add rb 1) dd).reverse PLy 0)) M)
theorem stepCK_eq (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) :
    stepCK x y d g M dd ra rb PLe PLy v j = stepC x y d g M dd ra rb PLe PLy v j := rfl
def okI (x y Re d : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  decide (Re ≤ e.2.1) && decide (e.2.2 ≤ y) &&
  (decide (e.2.1 ≤ Re) || (decide (2 ≤ e.2.1) &&
    decide (y ≤ x / (e.2.1 - 1) / (2 * ((e.1 + 1) * 2 ^ d) + 1)))) &&
  (decide (e.2.2 = y) || decide (x / (e.2.2 + 1) / (2 * (e.1 * 2 ^ d) + 1) ≤ e.2.2 + 1))
def allOk (x y Re d : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | j0, e :: t => decide (e.1 = j0) && okI x y Re d e && allOk x y Re d (j0 + 1) t
noncomputable def runI (x y d g M dd : ℕ) (PLe PLy : List ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ × ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ → ℕ × ℕ) (fun v => v)
    (fun e _ ih v => ih (stepCK x y d g M dd e.2.1 e.2.2 PLe PLy v e.1)) l
theorem blockI {x y Re ke d g M dd : ℕ} {PLe PLy : List ℕ}
    (hPLy : H2Masks.PrimeList y PLy) (hs : PLy.Pairwise (· < ·)) (hPLe : H2Masks.PrimeList (ke - 1) PLe)
    (hke : 3 ≤ ke) (hdg : d < g) (hdd : y + 1 ≤ 2 ^ dd) (hy2 : y * y ≤ x) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (j0 : ℕ) (v : ℕ × ℕ), allOk x y Re d j0 l = true →
      QI x y Re ke (2 ^ d) M j0 v → QI x y Re ke (2 ^ d) M (j0 + l.length) (runI x y d g M dd PLe PLy l v) := by
  intro l
  induction l with
  | nil => intro j0 v _ h; exact h
  | cons e t ih =>
    intro j0 v hok hQ
    simp only [allOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨he, hk⟩, ht⟩ := hok
    simp only [okI, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
    have hQ' : QI x y Re ke (2 ^ d) M (j0 + 1) (stepCK x y d g M dd e.2.1 e.2.2 PLe PLy v e.1) := by
      rw [stepCK_eq, stepC_eq hs]
      subst he
      have hhi : ∀ r ∈ Sset Re y, e.2.2 < r → x / r / (2 * (e.1 * 2 ^ d) + 1) ≤ r := by
        rcases h4 with h | h
        · intro r hr hlt; simp only [Sset, mem_filter, mem_Icc] at hr; omega
        · exact hhi_of h
      exact stepI_spec hPLy hPLe hke hdg hdd h1 h2 hy2 (hlo_of h3) hhi hQ rfl
    have := ih (j0 + 1) _ ht hQ'
    rw [List.length_cons, show j0 + (t.length + 1) = j0 + 1 + t.length by omega]
    exact this
end H2Cursor
end

section
open H2Seg H2SegT H2Demo H2Masks
namespace H2FastTable
def period (p d : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun k t => Nat.lor t (Nat.shiftLeft t (Nat.mul p (Nat.pow 2 k)))) d
theorem period_eq (p d : ℕ) : period p d = periodic p d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (period p d ||| (period p d <<< _)) = (periodic p d ||| (periodic p d <<< _))
    rw [ih]
def pattern (p S : ℕ) := Nat.xor (period p (depthOf S p)) (Nat.sub (Nat.pow 2 (Nat.add S p)) 1)
def update (A S p m : ℕ) :=
  Nat.land m (Nat.shiftRight (pattern p S) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
noncomputable def fold (A S : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih m =>
    ih (Bool.rec m (update A S p m) (Nat.beq (Nat.mod p 2) 1))) l
theorem fold_eq (A S : ℕ) (l : List ℕ) (m : ℕ) :
    fold A S l m = sieveSeg A S (primePats S l) m := by
  induction l generalizing m with
  | nil => rfl
  | cons p l ih =>
    unfold primePats
    rw [List.filter_cons]
    cases h : Nat.beq (Nat.mod p 2) 1 with
    | false =>
      change fold A S l (Bool.rec (motive := fun _ => ℕ) m _ (Nat.beq (Nat.mod p 2) 1)) = _
      rw [h]
      exact ih _
    | true =>
      change fold A S l (Bool.rec (motive := fun _ => ℕ) m _ (Nat.beq (Nat.mod p 2) 1)) = _
      rw [h]
      change fold A S l (update A S p m) = sieveSeg A S (primePats S l) (clr A m p (depthOf S p) S)
      rw [ih]
      unfold update pattern clr cpat
      rw [period_eq]
noncomputable def table (A S : ℕ) (l : List ℕ) := fold A S l (Nat.sub (Nat.pow 2 S) 1)
theorem table_eq (A S : ℕ) (l : List ℕ) : table A S l = segTab A S l := fold_eq .. 
end H2FastTable
end

section
open Finset
namespace H2Rank
theorem sum_rank (s : Finset ℕ) :
    2 * ∑ p ∈ s, (s.filter (· < p)).card = s.card * (s.card - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha]
    have h1 : ((insert a s).filter (· < a)).card = s.card := by
      rw [filter_insert, if_neg (lt_irrefl a)]
      congr 1; exact filter_true_of_mem (fun q hq => hlt q hq)
    have h2 : ∀ p ∈ s, ((insert a s).filter (· < p)).card = (s.filter (· < p)).card := by
      intro p hp
      rw [filter_insert, if_neg (by have := hlt p hp; omega)]
    rw [sum_congr rfl h2, h1, mul_add, ih]
    rcases Nat.eq_zero_or_pos s.card with h | h
    · rw [h]
    · cases hc : s.card with
      | zero => omega
      | succ m => simp [Nat.succ_sub_one]; ring
theorem pi_sub_one {y p : ℕ} (hp : y + 1 ≤ p) :
    Nat.primeCounting (p - 1) = Nat.primeCounting y +
      ((Ico (y + 1) p).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  rw [← card_union_of_disjoint]
  · congr 1; ext q; simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ico]
    by_cases hq : q.Prime <;> simp [hq]; omega
  · rw [disjoint_left]; intro q h1 h2
    simp only [Nat.mem_primesLE, mem_filter, mem_Ico] at h1 h2; omega
theorem sum_pi_sub_one (y K : ℕ) :
    2 * ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) =
      2 * ((Ico (y + 1) K).filter Nat.Prime).card * Nat.primeCounting y +
        ((Ico (y + 1) K).filter Nat.Prime).card * (((Ico (y + 1) K).filter Nat.Prime).card - 1) := by
  set s := (Ico (y + 1) K).filter Nat.Prime with hs
  have h : ∀ p ∈ s, Nat.primeCounting (p - 1) = Nat.primeCounting y + (s.filter (· < p)).card := by
    intro p hp
    simp only [hs, mem_filter, mem_Ico] at hp
    rw [pi_sub_one hp.1.1]
    congr 1
    congr 1; ext q; simp only [hs, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [sum_congr rfl h, sum_add_distrib, mul_add, ← sum_rank s, sum_const, smul_eq_mul]
  ring
end H2Rank
end

section
open Finset H2TargetOrd H2SegT H2Pop H2Primes H2Masks H2Phi
namespace H2TargetRank
theorem primeCount_list {y : ℕ} {l : List ℕ} (h : PrimeList y l) :
    Nat.primeCounting y = l.length := by
  have hs : Nat.primesLE y = l.toFinset := by
    ext p
    rw [Nat.mem_primesLE, List.mem_toFinset, h.mem]
    exact and_comm
  rw [← Nat.primesLE_card_eq_primeCounting, hs, List.toFinset_card_of_nodup h.nodup]
set_option maxRecDepth 100000 in
def size2399 : (primes 2399).length = 357 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi2399 : Nat.primeCounting 2399 = 357 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size2399
set_option maxRecDepth 100000 in
def size22301 : (primes 22301).length = 2498 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi22301 : Nat.primeCounting 22301 = 2498 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size22301
set_option maxRecDepth 100000 in
theorem step {a t c d : ℕ} (ha : Fc 2400 a = c) (ht : t ≤ 131072)
    (hn : a+t < 16777215) (hd : d < 16777215)
    (h : (c + classSum (segTab a 131072 (primes 2399) % 2^t) 24 13 24) % 16777215 = d) :
    Fc 2400 (a+t) = d := by
  have he := Fc_seg (A := a) (k := 2400) (W := 13) (g := 24) (M := 16777215)
    (primes_ok (y := 2399) (by decide) (by decide)) (by decide) ht
    (by decide) (by decide) (by decide)
  have hb : Fc 2400 (a+t) ≤ a+t := by
    unfold Fc
    exact (card_filter_le _ _).trans_eq (card_range _)
  unfold Nat.ModEq at he
  rw [ha, Nat.mod_eq_of_lt (lt_of_le_of_lt hb hn), h] at he
  exact he
set_option maxRecDepth 100000 in
theorem fc0 : Fc 2400 0 = 0 := by simp [Fc]
set_option maxRecDepth 100000 in
def seg131072 : (0 + classSum (segTab 0 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 22644 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc131072 : Fc 2400 131072 = 22644 :=
  step (t := 131072) fc0 (by decide) (by decide) (by decide) seg131072
set_option maxRecDepth 100000 in
def seg262144 : (22644 + classSum (segTab 131072 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 43034 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc262144 : Fc 2400 262144 = 43034 :=
  step (t := 131072) fc131072 (by decide) (by decide) (by decide) seg262144
set_option maxRecDepth 100000 in
def seg393216 : (43034 + classSum (segTab 262144 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 62590 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc393216 : Fc 2400 393216 = 62590 :=
  step (t := 131072) fc262144 (by decide) (by decide) (by decide) seg393216
set_option maxRecDepth 100000 in
def seg524288 : (62590 + classSum (segTab 393216 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 81669 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc524288 : Fc 2400 524288 = 81669 :=
  step (t := 131072) fc393216 (by decide) (by decide) (by decide) seg524288
set_option maxRecDepth 100000 in
def seg655360 : (81669 + classSum (segTab 524288 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 100430 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc655360 : Fc 2400 655360 = 100430 :=
  step (t := 131072) fc524288 (by decide) (by decide) (by decide) seg655360
set_option maxRecDepth 100000 in
def seg786432 : (100430 + classSum (segTab 655360 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 118912 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc786432 : Fc 2400 786432 = 118912 :=
  step (t := 131072) fc655360 (by decide) (by decide) (by decide) seg786432
set_option maxRecDepth 100000 in
def seg917504 : (118912 + classSum (segTab 786432 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 137168 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc917504 : Fc 2400 917504 = 137168 :=
  step (t := 131072) fc786432 (by decide) (by decide) (by decide) seg917504
set_option maxRecDepth 100000 in
def seg1048576 : (137168 + classSum (segTab 917504 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 155255 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1048576 : Fc 2400 1048576 = 155255 :=
  step (t := 131072) fc917504 (by decide) (by decide) (by decide) seg1048576
set_option maxRecDepth 100000 in
def seg1179648 : (155255 + classSum (segTab 1048576 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 173158 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1179648 : Fc 2400 1179648 = 173158 :=
  step (t := 131072) fc1048576 (by decide) (by decide) (by decide) seg1179648
set_option maxRecDepth 100000 in
def seg1310720 : (173158 + classSum (segTab 1179648 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 190952 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1310720 : Fc 2400 1310720 = 190952 :=
  step (t := 131072) fc1179648 (by decide) (by decide) (by decide) seg1310720
set_option maxRecDepth 100000 in
def seg1441792 : (190952 + classSum (segTab 1310720 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 208658 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1441792 : Fc 2400 1441792 = 208658 :=
  step (t := 131072) fc1310720 (by decide) (by decide) (by decide) seg1441792
set_option maxRecDepth 100000 in
def seg1572864 : (208658 + classSum (segTab 1441792 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 226193 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1572864 : Fc 2400 1572864 = 226193 :=
  step (t := 131072) fc1441792 (by decide) (by decide) (by decide) seg1572864
set_option maxRecDepth 100000 in
def seg1665233 : (226193 + classSum (segTab 1572864 131072 (primes 2399) % 2^92369) 24 13 24) % 16777215 = 238579 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1665233 : Fc 2400 1665233 = 238579 :=
  step (t := 92369) fc1572864 (by decide) (by decide) (by decide) seg1665233
set_option maxRecDepth 100000 in
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
set_option maxRecDepth 100000 in
theorem pi3330466 : Nat.primeCounting 3330466 = 238935 :=
  pi_from_fc (z := 3330466) (by decide) (by decide) (by decide) (by decide) (by decide)
    fc1665233 pi2399
end H2TargetRank
end

section
open H2P2 H2TargetOrd H2TargetRank H2Primes H2Masks
namespace H2Blocks
abbrev V := ℕ × ℕ
def run (f : V → ℕ → V) (s : ℕ) (v : V) : ℕ → V
  | 0 => v
  | n+1 => f (run f s v n) (Nat.add s n)
theorem run_ind {f : V → ℕ → V} {I : ℕ → V → Prop} {s n : ℕ} {v : V}
    (h : I s v) (hf : ∀ j, j < n → ∀ u, I (s+j) u → I (s+j+1) (f u (s+j))) :
    I (s+n) (run f s v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact hf n (by omega) _ (ih (fun j hj => hf j (by omega)))
noncomputable def trans (x Y K M g c kt : ℕ) : V → ℕ → V :=
  p2stepW x Y K 262144 16 g M 2400 c 512 512 7 (primes (kt-1)) (primes 2399)
end H2Blocks
end

section
open H2Grouped H2GroupedMiddle H2Pop H2P2 H2Blocks H2SegT H2Glue H2Masks
namespace H2GroupedP2
def bounded (D T t g W : ℕ) :=
  if Nat.ble t (Nat.mul g (Nat.pow 2 W)) then grouped D T t g
  else classSum (Nat.mod T (Nat.pow 2 t)) g W g
theorem bounded_ok {T t g W M : ℕ} (hg : 0 < g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M]) :
    bounded (sumClasses T g W) T t g W ≡ classSum (T%2^t) g W g [MOD M] := by
  unfold bounded
  split
  · rw [sumClasses_eq]
    exact grouped_ok hg h6 hm (Nat.ble_eq.mp ‹_›)
  · rfl
noncomputable def step (x Y K M g c : ℕ) (lt lp : List ℕ) (v : V) (s : ℕ) : V :=
  let A := Nat.mul s 262144
  let T := H2FastTable.table A 262144 lt
  let D := sumClasses T g 16
  let ps := p2list x Y K 262144 2400 s lp 0
  (Nat.mod (Nat.add v.1 D) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
     (lsum (fun p => bounded D T (Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) A) g 16) ps)) M)
end H2GroupedP2
end

section
open H2Blocks H2GroupedMiddle H2GroupedP2 H2P2 H2Glue H2Pop H2Demo
namespace H2Wheel
def compress (t : ℕ) := Nat.sub t (Nat.div (Nat.add t 1) 3)
def val (i : ℕ) := 3*i+1+i%2
def seed (p : ℕ) :=
  Nat.lor (Nat.pow 2 (compress (Nat.div p 2))) (Nat.pow 2 (compress (Nat.div (Nat.mul 5 p) 2)))
def tile (P d base : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) base
  (fun k t => Nat.lor t (Nat.shiftLeft t (Nat.mul P (Nat.pow 2 k)))) d
def pattern (p C : ℕ) :=
  let P := Nat.mul 2 p
  Nat.xor (tile P (depthOf C P) (seed p)) (Nat.sub (Nat.pow 2 (Nat.add C P)) 1)
noncomputable def wheelTable (a C len : ℕ) (l : List ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih T =>
    ih (Bool.rec T (Nat.land T (Nat.shiftRight (pattern p C) (Nat.mod a (Nat.mul 2 p)))) (Nat.ble 5 p)))
    l (Nat.sub (Nat.pow 2 len) 1)
noncomputable def eval (x Y K M g c : ℕ) (lt lp : List ℕ) (v : V) (s : ℕ) : V :=
  let A := Nat.mul s 262144
  let a := compress A
  let T := wheelTable a 174764 (Nat.sub (compress (Nat.add A 262144)) a) lt
  let D := sumClasses T g 16
  let ps := p2list x Y K 262144 2400 s lp 0
  (Nat.mod (Nat.add v.1 D) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
     (lsum (fun p => bounded D T (Nat.sub (compress (Nat.div (Nat.add (Nat.div x p) 1) 2)) a) g 16) ps)) M)
end H2Wheel
end

section
open Finset hiding val
open H2Wheel H2Count H2Pop H2SegT H2Masks
namespace H2WheelProof
theorem val_eq (c : ℕ) : val c = 3 * c + 1 + c % 2 := rfl
theorem compress_eq (t : ℕ) : compress t = t - (t + 1) / 3 := rfl
theorem val_odd (c : ℕ) : val c % 2 = 1 := by rw [val_eq]; omega
theorem val_three (c : ℕ) : val c % 3 ≠ 0 := by rw [val_eq]; omega
theorem val_inj {a b : ℕ} (h : val a = val b) : a = b := by rw [val_eq, val_eq] at h; omega
theorem val_shift (r q p : ℕ) : val (r + 2 * p * q) = val r + 6 * p * q := by
  rw [val_eq, val_eq]
  have : (r + 2 * p * q) % 2 = r % 2 := by
    rw [show r + 2 * p * q = r + 2 * (p * q) by ring]; omega
  rw [this]; ring
theorem val_compress {i : ℕ} (h : i % 3 ≠ 1) : val (compress i) = 2 * i + 1 := by
  rw [val_eq, compress_eq]; omega
theorem compress_val (c : ℕ) : compress ((val c - 1) / 2) = c ∧ ((val c - 1) / 2) % 3 ≠ 1 ∧
    2 * ((val c - 1) / 2) + 1 = val c := by
  rw [val_eq, compress_eq]; omega
theorem compress_mono {a b : ℕ} (h : a ≤ b) : compress a ≤ compress b := by
  rw [compress_eq, compress_eq]; omega
theorem compress_lt_iff {i j : ℕ} (hi : i % 3 ≠ 1) : compress i < compress j ↔ i < j := by
  rw [compress_eq, compress_eq]; omega
theorem le_compress_iff {i j : ℕ} (hi : i % 3 ≠ 1) : compress j ≤ compress i ↔ j ≤ i := by
  rw [compress_eq, compress_eq]; omega
theorem seed_pos (p : ℕ) (hp : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    val (compress (p / 2)) = p ∧ val (compress (5 * p / 2)) = 5 * p := by
  constructor
  · rw [val_compress (by omega)]; omega
  · rw [val_compress (by omega)]; omega
theorem seeds_lt (p : ℕ) (h5 : 5 ≤ p) : compress (p / 2) < 2 * p ∧ compress (5 * p / 2) < 2 * p := by
  rw [compress_eq, compress_eq]; omega
theorem dvd_val_iff {p c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p ∣ val c ↔ (c % (2 * p) = compress (p / 2) ∨ c % (2 * p) = compress (5 * p / 2)) := by
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨e1, e5⟩ := seed_pos p hodd h3
  obtain ⟨l1, l5⟩ := seeds_lt p h5
  set r := c % (2 * p)
  have hc : c = r + 2 * p * (c / (2 * p)) := (Nat.mod_add_div c (2 * p)).symm
  have hr : r < 2 * p := Nat.mod_lt _ (by omega)
  have hv : val c = val r + 6 * p * (c / (2 * p)) := by
    have := val_shift r (c / (2 * p)) p; rw [← hc] at this; exact this
  rw [hv]
  have hdvd : p ∣ val r + 6 * p * (c / (2 * p)) ↔ p ∣ val r :=
    Nat.dvd_add_left (Dvd.intro (6 * (c / (2 * p))) (by ring))
  rw [hdvd]
  constructor
  · rintro ⟨m, hm⟩
    have hvr : val r < 6 * p + 2 := by rw [val_eq]; omega
    have hm6 : m < 7 := by nlinarith
    have hmo : m % 2 = 1 := by
      have := val_odd r; rw [hm] at this
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk; exfalso; rw [show p * (k + k) = 2 * (p * k) by ring] at this; omega
      · omega
    have hm3 : m % 3 ≠ 0 := by
      intro h0
      have := val_three r; rw [hm] at this
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [show p * (3 * k) = 3 * (p * k) by ring] at this; omega
    have : m = 1 ∨ m = 5 := by omega
    rcases this with rfl | rfl
    · left; apply val_inj; rw [e1, hm]; ring
    · right; apply val_inj; rw [e5, hm]; ring
  · rintro (h | h)
    · rw [h, e1]
    · rw [h, e5]; exact Dvd.intro_left 5 rfl
theorem testBit_tile {P base : ℕ} (hP : 0 < P) (hb : base < 2 ^ P) (d k : ℕ) :
    (tile P d base).testBit k = (decide (k < P * 2 ^ d) && base.testBit (k % P)) := by
  induction d generalizing k with
  | zero =>
    show base.testBit k = _
    simp only [pow_zero, Nat.mul_one]
    by_cases h : k < P
    · simp [h, Nat.mod_eq_of_lt h]
    · simp only [h, decide_false, Bool.false_and]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
  | succ d ih =>
    show (tile P d base ||| (tile P d base <<< (P * 2 ^ d))).testBit k = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
    have hdouble : P * 2 ^ (d + 1) = P * 2 ^ d + P * 2 ^ d := by rw [pow_succ]; ring
    have hdv : (P * 2 ^ d) % P = 0 := by simp
    by_cases hk : k < P * 2 ^ d
    · have : ¬ P * 2 ^ d ≤ k := by omega
      simp [hk, this, show k < P * 2 ^ (d + 1) by omega]
    · have hle : P * 2 ^ d ≤ k := by omega
      have hmod : (k - P * 2 ^ d) % P = k % P := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        rw [Nat.add_mod, hdv, Nat.add_zero, Nat.mod_mod]
      have hiff : (k - P * 2 ^ d < P * 2 ^ d) ↔ k < P * 2 ^ (d + 1) := by omega
      simp [hk, hle, hmod, hiff]
theorem testBit_seed {p j : ℕ} : (seed p).testBit j = (decide (j = compress (p / 2)) || decide (j = compress (5 * p / 2))) := by
  show (2 ^ compress (p / 2) ||| 2 ^ compress (5 * p / 2)).testBit j = _
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp [eq_comm]
theorem seed_lt {p : ℕ} (h5 : 5 ≤ p) : seed p < 2 ^ (2 * p) := by
  obtain ⟨l1, l5⟩ := seeds_lt p h5
  show 2 ^ compress (p / 2) ||| 2 ^ compress (5 * p / 2) < _
  exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) l1) (Nat.pow_lt_pow_right (by norm_num) l5)
theorem testBit_pattern {p C k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hk : k < C + 2 * p) :
    (pattern p C).testBit k = decide (¬ p ∣ val k) := by
  have hP : 0 < 2 * p := by omega
  have hdep : C + 2 * p ≤ 2 * p * 2 ^ H2Demo.depthOf C (2 * p) :=
    (Nat.lt_mul_div_succ (C + 2 * p) hP).le.trans
      (Nat.mul_le_mul_left _ (@Nat.lt_log2_self ((C + 2 * p) / (2 * p))))
  show (tile (2 * p) (H2Demo.depthOf C (2 * p)) (seed p) ^^^ (2 ^ (C + 2 * p) - 1)).testBit k = _
  rw [Nat.testBit_xor, testBit_tile hP (seed_lt h5), Nat.testBit_two_pow_sub_one, testBit_seed]
  simp only [dvd_val_iff hp h5]
  simp only [show k < 2 * p * 2 ^ H2Demo.depthOf C (2 * p) by omega, hk, decide_true, Bool.true_and]
  cases h1 : decide (k % (2 * p) = compress (p / 2)) <;> cases h2 : decide (k % (2 * p) = compress (5 * p / 2)) <;>
    simp_all
noncomputable def wfold (a C : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih T =>
    ih (Bool.rec T (Nat.land T (Nat.shiftRight (pattern p C) (Nat.mod a (Nat.mul 2 p)))) (Nat.ble 5 p))) l
theorem wheelTable_eq (a C len : ℕ) (l : List ℕ) :
    wheelTable a C len l = wfold a C l (Nat.sub (Nat.pow 2 len) 1) := rfl
theorem testBit_wfold {a C j : ℕ} (hj : j < C) : ∀ (l : List ℕ) (T : ℕ), (∀ p ∈ l, p.Prime) →
    ((wfold a C l T).testBit j = true ↔ (T.testBit j = true ∧ ∀ p ∈ l, 5 ≤ p → ¬ p ∣ val (a + j))) := by
  intro l
  induction l with
  | nil => intro T _; simp [wfold]
  | cons p t ih =>
    intro T hl
    have hp := hl p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hl q (by simp [hq])
    show (wfold a C t (Bool.rec (motive := fun _ => ℕ) T _ (Nat.ble 5 p))).testBit j = true ↔ _
    by_cases h5 : 5 ≤ p
    · rw [Nat.ble_eq.mpr h5, ih _ ht]
      have hb : (Nat.land T (Nat.shiftRight (pattern p C) (Nat.mod a (Nat.mul 2 p)))).testBit j =
          (T.testBit j && decide (¬ p ∣ val (a + j))) := by
        show (T &&& (pattern p C >>> (a % (2 * p)))).testBit j = _
        rw [Nat.testBit_and, Nat.testBit_shiftRight,
          testBit_pattern hp h5 (by have := Nat.mod_lt a (show 0 < 2 * p by omega); omega)]
        congr 2
        apply propext
        rw [dvd_val_iff hp h5, dvd_val_iff hp h5]
        rw [show (a % (2 * p) + j) % (2 * p) = (a + j) % (2 * p) by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]]
      rw [hb]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun _ => h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2 h5⟩, h3⟩
    · rw [Bool.eq_false_iff.mpr (fun h => h5 (Nat.ble_eq.mp h)), ih _ ht]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨h1, h3⟩; exact ⟨h1, fun h => absurd h h5, h3⟩
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
theorem surv_iff_wheel {kt n : ℕ} {lt : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    Surv kt n ↔ ∀ p ∈ lt, 5 ≤ p → ¬ p ∣ n := by
  constructor
  · intro h p hp _ hd
    obtain ⟨hpr, hpk⟩ := (hPL.mem p).mp hp
    exact h p (by omega) hpr.two_le hd
  · intro h m hm hm2 hd
    have hq := Nat.minFac_prime (show m ≠ 1 by omega)
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hd
    have hq2 : m.minFac ≠ 2 := by intro he; rw [he] at hqn; omega
    have hq3 : m.minFac ≠ 3 := by intro he; rw [he] at hqn; omega
    have hq5 : 5 ≤ m.minFac := by
      have := hq.two_le
      rcases (show m.minFac = 4 ∨ 5 ≤ m.minFac by omega) with h4 | h4
      · exact absurd (h4 ▸ hq) (by decide)
      · exact h4
    exact h _ ((hPL.mem _).mpr ⟨hq, by omega⟩) hq5 hqn
theorem wfold_le (a C : ℕ) : ∀ (l : List ℕ) (T : ℕ), wfold a C l T ≤ T := by
  intro l; induction l with
  | nil => intro T; exact le_rfl
  | cons p t ih =>
    intro T
    show wfold a C t (Bool.rec (motive := fun _ => ℕ) T _ (Nat.ble 5 p)) ≤ T
    cases Nat.ble 5 p
    · exact ih T
    · exact le_trans (ih _) Nat.and_le_left
theorem wheel_count {A t len C kt N : ℕ} {lt : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (hlen : compress (A + t) - compress A ≤ len) (hC : len ≤ C) :
    cntBits (wheelTable (compress A) C len lt % 2 ^ (compress (A + t) - compress A)) N =
      ((Ico A (A + t)).filter (fun i => Surv kt (2 * i + 1))).card ∨
    N < compress (A + t) - compress A := by
  by_cases hN : N < compress (A + t) - compress A
  · exact Or.inr hN
  left
  set a := compress A
  set t' := compress (A + t) - a
  have hprime : ∀ p ∈ lt, p.Prime := fun p hp => ((hPL.mem p).mp hp).1
  have hbit : ∀ j, j < t' → ((wheelTable a C len lt).testBit j = true ↔
      ∀ p ∈ lt, 5 ≤ p → ¬ p ∣ val (a + j)) := by
    intro j hj
    rw [wheelTable_eq, testBit_wfold (by omega) lt _ hprime]
    show (2 ^ len - 1).testBit j = true ∧ _ ↔ _
    rw [Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_true_eq, show j < len by omega, true_and]
  symm
  unfold cntBits
  apply card_bij (fun i _ => compress i - a)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, hs⟩ := hi
    have hi3 : i % 3 ≠ 1 := by
      intro h; exact hs 3 (by omega) (by norm_num) (Nat.dvd_of_mod_eq_zero (by omega))
    have hca : a ≤ compress i := compress_mono h1
    have hlt : compress i < compress (A + t) := (compress_lt_iff hi3).mpr h2
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, by omega, (hbit _ (by omega)).mpr ?_⟩
    rw [show a + (compress i - a) = compress i by omega, val_compress hi3]
    exact (surv_iff_wheel hPL hk (by omega) (by omega)).mp hs
  · intro i1 h1 i2 h2 h
    simp only [mem_filter, mem_Ico] at h1 h2
    have e1 : i1 % 3 ≠ 1 := by
      intro h; exact h1.2 3 (by omega) (by norm_num) (Nat.dvd_of_mod_eq_zero (by omega))
    have e2 : i2 % 3 ≠ 1 := by
      intro h; exact h2.2 3 (by omega) (by norm_num) (Nat.dvd_of_mod_eq_zero (by omega))
    have m1 := compress_mono h1.1.1; have m2 := compress_mono h2.1.1
    have : compress i1 = compress i2 := by omega
    have v := congrArg val this
    rw [val_compress e1, val_compress e2] at v
    omega
  · intro j hj
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨_, hjt, hb⟩ := hj
    obtain ⟨hc, hi3, hv⟩ := compress_val (a + j)
    set i := (val (a + j) - 1) / 2
    refine ⟨i, ?_, by rw [hc]; omega⟩
    simp only [mem_filter, mem_Ico]
    have hlo : A ≤ i := (le_compress_iff hi3).mp (by rw [hc]; omega)
    have hhi : i < A + t := (compress_lt_iff hi3).mp (by rw [hc]; omega)
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    rw [hv]
    exact (surv_iff_wheel hPL hk (val_odd _) (val_three _)).mpr ((hbit j hjt).mp hb)
theorem wheelTable_lt (a C len : ℕ) (l : List ℕ) : wheelTable a C len l < 2 ^ len := by
  rw [wheelTable_eq]
  have := wfold_le a C l (Nat.sub (Nat.pow 2 len) 1)
  have h : Nat.sub (Nat.pow 2 len) 1 < 2 ^ len := by
    show 2 ^ len - 1 < 2 ^ len; have : 0 < 2 ^ len := by positivity
    omega
  omega
theorem cnt_mod_big {s n m N : ℕ} (hs : s < 2 ^ n) (hm : n ≤ m) : cntBits (s % 2 ^ m) N = cntBits s N := by
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hm))]
theorem prefix_same {A kt N S C : ℕ} {lt : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (hN : S ≤ N) (hlen : compress (A + S) - compress A ≤ C) (hNl : compress (A + S) - compress A ≤ N) (tg : ℕ) :
    cntBits (wheelTable (compress A) C (compress (A + S) - compress A) lt %
        2 ^ (compress tg - compress A)) N =
      cntBits (segTab A S lt % 2 ^ (tg - A)) N := by
  have hseg (t : ℕ) (ht : t ≤ S) : cntBits (segTab A S lt % 2 ^ t) N =
      ((Ico A (A + t)).filter (fun i => Surv kt (2 * i + 1))).card :=
    seg_count (by omega) ht primePats_valid (primePats_complete hPL (by omega)) N (by omega)
  have hwh (t : ℕ) (ht : t ≤ S) :
      cntBits (wheelTable (compress A) C (compress (A + S) - compress A) lt %
        2 ^ (compress (A + t) - compress A)) N =
      ((Ico A (A + t)).filter (fun i => Surv kt (2 * i + 1))).card := by
    have hl : compress (A + t) - compress A ≤ compress (A + S) - compress A := by
      have := compress_mono (show A + t ≤ A + S by omega); omega
    rcases wheel_count (N := N) hPL hk hl hlen with h | h
    · exact h
    · exfalso; have := compress_mono (show A + t ≤ A + S by omega); omega
  by_cases h1 : tg ≤ A
  · have : compress tg - compress A = 0 := by have := compress_mono h1; omega
    rw [this, show tg - A = 0 by omega]
    simp [cntBits, Nat.mod_one]
  · by_cases h2 : tg ≤ A + S
    · have := hwh (tg - A) (by omega)
      rw [show A + (tg - A) = tg by omega] at this
      rw [this, hseg _ (by omega), show A + (tg - A) = tg by omega]
    · have hw := hwh S le_rfl
      have hs := hseg S le_rfl
      rw [cnt_mod_big (wheelTable_lt _ _ _ _) (by have := compress_mono (show A + S ≤ tg by omega); omega)]
      rw [cnt_mod_big (H2P2.segTab_lt _ _ _) (by omega)]
      rw [cnt_mod_big (wheelTable_lt _ _ _ _) le_rfl] at hw
      rw [cnt_mod_big (H2P2.segTab_lt _ _ _) le_rfl] at hs
      rw [hw, hs]
theorem eval_eq {x Y K M g c kt : ℕ} {lt lp : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (hg : 4 ≤ g) (h6 : g ≤ 6) (hm : 2 ^ g ≡ 1 [MOD M]) (v : H2Blocks.V) (s : ℕ) :
    eval x Y K M g c lt lp v s = H2P2.p2step x Y K 262144 16 g M 2400 c lt lp v s := by
  have hN : 262144 ≤ g * 2 ^ 16 := by norm_num; omega
  set A := s * 262144
  have hcs : ∀ T, classSum T g 16 g ≡ cntBits T (g * 2 ^ 16) [MOD M] := fun T =>
    classSum_count (by omega) hm
  have key : ∀ tg, classSum (wheelTable (compress A) 174764 (compress (A + 262144) - compress A) lt %
      2 ^ (compress tg - compress A)) g 16 g ≡ classSum (segTab A 262144 lt % 2 ^ (tg - A)) g 16 g [MOD M] := by
    intro tg
    refine (hcs _).trans ?_
    rw [prefix_same hPL hk hN (by rw [compress_eq, compress_eq]; omega) (by rw [compress_eq, compress_eq]; omega) tg]
    exact (hcs _).symm
  have hfull : H2GroupedMiddle.sumClasses (wheelTable (compress A) 174764 (compress (A + 262144) - compress A) lt) g 16 ≡
      classSum (segTab A 262144 lt) g 16 g [MOD M] := by
    rw [H2GroupedMiddle.sumClasses_eq]
    have := key (A + 262144)
    rw [Nat.mod_eq_of_lt (wheelTable_lt _ _ _ _), show A + 262144 - A = 262144 by omega,
      Nat.mod_eq_of_lt (H2P2.segTab_lt _ _ _)] at this
    exact this
  unfold eval H2P2.p2step
  apply Prod.ext
  · exact Nat.ModEq.add_left _ hfull
  · show (_ + _ + _) % M = (_ + _ + _) % M
    have h1 := hfull
    refine Nat.ModEq.add (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ (Nat.ModEq.add_right _ ?_))) ?_
    · exact Nat.ModEq.refl _
    · apply H2P2.lsum_modEq
      intro p _
      refine (H2GroupedP2.bounded_ok (by omega) h6 hm).trans ?_
      exact key _
end H2WheelProof
end

section
open H2Blocks H2GroupedMiddle H2GroupedP2 H2P2 H2Glue H2Pop H2Demo H2Wheel H2FastMid H2FastLog
open H2Primes H2Enum H2Masks
namespace H2WheelF
def patternF (p C : ℕ) :=
  let P := Nat.mul 2 p
  Nat.xor (tile P (depthF C P) (seed p)) (Nat.sub (Nat.pow 2 (Nat.add C P)) 1)
theorem patternF_fun : patternF = pattern := by
  funext p C; simp only [patternF, depthF_fun]; rfl
noncomputable def wheelTableF (a C len : ℕ) (l : List ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih T =>
    ih (Bool.rec T (Nat.land T (Nat.shiftRight (patternF p C) (Nat.mod a (Nat.mul 2 p)))) (Nat.ble 5 p)))
    l (Nat.sub (Nat.pow 2 len) 1)
theorem wheelTableF_fun : wheelTableF = wheelTable := by
  funext a C len l; simp only [wheelTableF, patternF_fun]; rfl
def tpat (p S : ℕ) := Nat.xor (periodicF p (depthF S p)) (Nat.sub (Nat.pow 2 (Nat.add S p)) 1)
def tupdate (A S p m : ℕ) :=
  Nat.land m (Nat.shiftRight (tpat p S) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
noncomputable def tfold (A S : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih m =>
    ih (Bool.rec m (tupdate A S p m) (Nat.beq (Nat.mod p 2) 1))) l
noncomputable def ttable (A S : ℕ) (l : List ℕ) := tfold A S l (Nat.sub (Nat.pow 2 S) 1)
theorem period_fun : H2FastTable.period = H2Seg.periodic := by
  funext p d; exact H2FastTable.period_eq p d
theorem ttable_fun : ttable = H2FastTable.table := by
  funext A S l
  simp only [ttable, tfold, tupdate, tpat, periodicF_fun, depthF_fun, H2FastTable.table,
    H2FastTable.fold, H2FastTable.update, H2FastTable.pattern, period_fun]
noncomputable def primesSegF (S k a b d : ℕ) (PL : List ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (ttable (Nat.div a 2) S PL)
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesSegF_fun : primesSegF = primesSeg := by
  funext S k a b d PL
  simp only [primesSegF, ttable_fun, H2FastTable.table_eq]; rfl
noncomputable def p2listF (x Y K S kp s : ℕ) (PLp : List ℕ) : ℕ → List ℕ := fun _ =>
  let a := pLo x Y S s
  let b := pHi x K S s
  let len := Nat.sub (Nat.div b 2) (Nat.div a 2)
  let dp := Nat.add (flog len) 1
  primesSegF (Nat.pow 2 dp) kp a b dp PLp
theorem p2listF_fun : p2listF = p2list := by
  funext x Y K S kp s PLp z; simp only [p2listF, flog_fun, primesSegF_fun]; rfl
noncomputable def evalF (x Y K M g c : ℕ) (lt lp : List ℕ) (v : V) (s : ℕ) : V :=
  let A := Nat.mul s 262144
  let a := compress A
  let T := wheelTableF a 174764 (Nat.sub (compress (Nat.add A 262144)) a) lt
  let D := sumClassesF T g 16
  let ps := p2listF x Y K 262144 2400 s lp 0
  (Nat.mod (Nat.add v.1 D) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
     (lsum (fun p => bounded D T (Nat.sub (compress (Nat.div (Nat.add (Nat.div x p) 1) 2)) a) g 16) ps)) M)
theorem evalF_fun : evalF = eval := by
  funext x Y K M g c lt lp v s
  simp only [evalF, eval, wheelTableF_fun, sumClassesF_fun, p2listF_fun]
theorem run_okFL {x Y K M g c kt s n : ℕ} {lt lp : List ℕ} {u v : V}
    (ht : PrimeList (kt-1) lt) (hp : PrimeList 2399 lp)
    (hk : 5 ≤ kt) (hY : 2400 ≤ Y) (hK : K ≤ 2400^2)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2*(s*262144)+1 ∧ 2*((s+n)*262144) < kt^2))
    (hg : 4 ≤ g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M])
    (hc : (c : ℤ) ≡ (Nat.primeCounting (Y-1) : ℤ) [ZMOD M])
    (hx : x < Y^3) (hxK : (K-1)^2 ≤ x)
    (hu : Q x Y K 262144 M s u) (hv : run (evalF x Y K M g c lt lp) s u n = v) :
    Q x Y K 262144 M (s+n) v := by
  rw [evalF_fun] at hv
  rw [← hv]
  apply run_ind hu
  intro j hj w hw
  rw [H2WheelProof.eval_eq ht hk hg h6 hm]
  apply p2_step (kt := kt) ht (by omega) (by omega) (by decide) (by omega) (by omega) hm hp (by decide)
    hY hK hc hx hxK hw _ rfl
  rcases hcase with h | ⟨h1,h2,h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, ?_, ?_⟩
    · exact h2.trans (by gcongr; exact Nat.le_add_right s j)
    · apply lt_of_le_of_lt _ h3
      rw [← Nat.succ_mul]
      gcongr
      omega
def filt (k : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun p _ ih => Bool.rec ih (p :: ih) (Nat.blt p k)) l
theorem filt_eq (k : ℕ) (l : List ℕ) : filt k l = l.filter (fun p => decide (p < k)) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    show Bool.rec (motive := fun _ => List ℕ) (filt k t) (p :: filt k t) (Nat.blt p k) = _
    rw [ih, List.filter_cons]
    by_cases h : p < k
    · simp [h, Nat.blt_eq.mpr h]
    · have : Nat.blt p k = false := by
        cases hb : Nat.blt p k
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) h
      simp [h, this]
theorem filt_ok {y k : ℕ} {l : List ℕ} (hl : PrimeList y l) (hk : k - 1 ≤ y) (k1 : 1 ≤ k) :
    PrimeList (k-1) (filt k l) := by
  rw [filt_eq]
  refine ⟨hl.nodup.filter _, fun p => ?_⟩
  rw [List.mem_filter, hl.mem]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩; exact ⟨hp, by omega⟩
  · rintro ⟨hp, h⟩; exact ⟨⟨hp, by omega⟩, by omega⟩
end H2WheelF
end

section
open H2WheelF H2Masks H2TargetOrd
namespace H2FL
set_option maxRecDepth 100000 in
def FL : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281,24317,24329,24337,24359,24371,24373,24379,24391,24407,24413,24419,24421,24439,24443,24469,24473,24481,24499,24509,24517,24527,24533,24547,24551,24571,24593,24611,24623,24631,24659,24671,24677,24683,24691,24697,24709,24733,24749,24763,24767,24781,24793,24799,24809,24821,24841,24847,24851,24859,24877,24889,24907,24917,24919,24923,24943,24953,24967,24971,24977,24979,24989,25013,25031,25033,25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25169,25171,25183,25189,25219,25229,25237,25243,25247,25253,25261,25301,25303,25307,25309,25321,25339,25343,25349,25357,25367,25373,25391,25409,25411,25423,25439,25447,25453,25457,25463,25469,25471,25523,25537,25541,25561,25577,25579,25583,25589,25601,25603,25609,25621,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25741,25747,25759,25763,25771,25793,25799,25801,25819,25841,25847,25849,25867,25873,25889,25903,25913,25919,25931,25933,25939,25943,25951,25969,25981,25997,25999,26003,26017,26021,26029,26041,26053,26083,26099,26107,26111,26113,26119,26141,26153,26161,26171,26177,26183,26189,26203,26209,26227,26237,26249,26251,26261,26263,26267,26293,26297,26309,26317,26321,26339,26347,26357,26371,26387,26393,26399,26407,26417,26423,26431,26437,26449,26459,26479,26489,26497,26501,26513,26539,26557,26561,26573,26591,26597,26627,26633,26641,26647,26669,26681,26683,26687,26693,26699,26701,26711,26713,26717,26723,26729,26731,26737,26759,26777,26783,26801,26813,26821,26833,26839,26849,26861,26863,26879,26881,26891,26893,26903,26921,26927,26947,26951,26953,26959,26981,26987,26993,27011,27017,27031,27043,27059,27061,27067,27073,27077,27091,27103,27107,27109,27127,27143,27179,27191,27197,27211,27239,27241,27253,27259,27271,27277,27281,27283,27299,27329,27337,27361,27367,27397,27407,27409,27427,27431,27437,27449,27457,27479,27481,27487,27509,27527,27529,27539,27541,27551,27581,27583,27611,27617,27631,27647,27653,27673,27689,27691,27697,27701,27733,27737,27739,27743,27749,27751,27763,27767,27773,27779,27791,27793,27799,27803,27809,27817,27823,27827,27847,27851,27883,27893,27901,27917,27919,27941,27943,27947,27953,27961,27967,27983,27997,28001,28019,28027,28031,28051,28057,28069,28081,28087,28097,28099,28109,28111,28123,28151,28163,28181,28183,28201,28211,28219,28229,28277,28279,28283,28289,28297,28307,28309,28319,28349,28351,28387,28393,28403,28409,28411,28429,28433,28439,28447,28463,28477,28493,28499,28513,28517,28537,28541,28547,28549,28559,28571,28573,28579,28591,28597,28603,28607,28619,28621,28627,28631,28643,28649,28657,28661,28663,28669,28687,28697,28703,28711,28723,28729,28751,28753,28759,28771,28789,28793,28807,28813,28817,28837,28843,28859,28867,28871,28879,28901,28909,28921,28927,28933,28949,28961,28979,29009,29017,29021,29023,29027,29033,29059,29063,29077,29101,29123,29129,29131,29137,29147,29153,29167,29173,29179,29191,29201,29207,29209,29221,29231,29243,29251,29269,29287,29297,29303,29311,29327,29333,29339,29347,29363,29383,29387,29389,29399,29401,29411,29423,29429,29437,29443,29453,29473,29483,29501,29527,29531,29537,29567,29569,29573,29581,29587,29599,29611,29629,29633,29641,29663,29669,29671,29683,29717,29723,29741,29753,29759,29761,29789,29803,29819,29833,29837,29851,29863,29867,29873,29879,29881,29917,29921,29927,29947,29959,29983,29989,30011,30013,30029,30047,30059,30071,30089,30091,30097,30103,30109,30113,30119,30133,30137,30139,30161,30169,30181,30187,30197,30203,30211,30223,30241,30253,30259,30269,30271,30293,30307,30313,30319,30323,30341,30347,30367,30389,30391,30403,30427,30431,30449,30467,30469,30491,30493,30497,30509,30517,30529,30539,30553,30557,30559,30577,30593,30631,30637,30643,30649,30661,30671,30677,30689,30697,30703,30707,30713,30727,30757,30763,30773,30781,30803,30809,30817,30829,30839,30841,30851,30853,30859,30869,30871,30881,30893,30911,30931,30937,30941,30949,30971,30977,30983,31013,31019,31033,31039,31051,31063,31069,31079,31081,31091]
set_option maxRecDepth 100000 in
theorem FL_eq : FL = primes 31110 := by decide +kernel
theorem FLok : PrimeList 31110 FL := FL_eq ▸ primes_ok (by decide) (by decide)
theorem sortedF (k : ℕ) : (filt k FL).Pairwise (· < ·) := by
  rw [filt_eq, FL_eq]; exact sorted31110.filter _
theorem okF {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 31111) : PrimeList (k-1) (filt k FL) :=
  filt_ok FLok (by omega) h1
end H2FL
end

section
open Finset
namespace H2EasyI
theorem QI_conv {x y Re ke D D' M j j' : ℕ} {v : ℕ × ℕ} (hD : 0 < D) (hD' : 0 < D')
    (he : j * D = j' * D') (h : QI x y Re ke D M j v) : QI x y Re ke D' M j' v := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨he ▸ h1, ?_⟩
  have hf : ∀ r p, (segOf D x r p < j ↔ segOf D' x r p < j') := by
    intro r p; unfold segOf; rw [Nat.div_lt_iff_lt_mul hD, Nat.div_lt_iff_lt_mul hD', he]
  have hs : ∀ r, (Pset r y).filter (fun p => segOf D x r p < j) =
      (Pset r y).filter (fun p => segOf D' x r p < j') := fun r => filter_congr (fun p _ => hf r p)
  simpa only [hs] using h2
end H2EasyI
end

section
namespace H2WheelF
open H2Blocks H2P2 H2TargetRank H2Wheel H2FastMid H2GroupedP2 H2Grouped H2Glue
noncomputable def evalM (x Y K M g c : ℕ) (lt lp : List ℕ) (v : V) (s : ℕ) : V :=
  let A := Nat.mul s 262144
  let a := compress A
  let T := wheelTableF a 174764 (Nat.sub (compress (Nat.add A 262144)) a) lt
  let D := sumClassesF T g 16
  let ps := p2listF x Y K 262144 2400 s lp 0
  (Nat.mod (Nat.add v.1 D) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
     (lsum (fun p => Nat.mod (bounded D T (Nat.sub (compress (Nat.div (Nat.add (Nat.div x p) 1) 2)) a) g 16) M) ps)) M)
theorem evalM_eq (x Y K M g c : ℕ) (lt lp : List ℕ) : evalM x Y K M g c lt lp = evalF x Y K M g c lt lp := by
  funext v s
  simp only [evalM, evalF]
  congr 1
  exact Nat.ModEq.add_left _ (lsum_modEq _ _ _ (fun p _ => Nat.mod_modEq _ _))
end H2WheelF
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev C := QI 11092009835083 22301 1825 2400 (2^10) 9
theorem q0 : C 0 (0,0) := QI_zero _ _ _ _ _ _
theorem adv (d g a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : QI 11092009835083 22301 1825 2400 (2^d) 9 a u)
    (hdg : d < g := by decide) (hlen : a+l.length=b := by decide)
    (hok : allOk 11092009835083 22301 1825 d a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 11092009835083 22301 d g 9 15 (filt 2400 FL) (filt 22302 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : QI 11092009835083 22301 1825 2400 (2^d) 9 b v := by
  have hh := blockI (Re := 1825) (ke := 2400) (dd := 15) (g := g)
    (okF (k := 22302) (by decide) (by decide)) (sortedF 22302) (okF (k := 2400) (by decide) (by decide))
    (by decide) hdg (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
theorem cv {D D' j j' : ℕ} {v : ℕ × ℕ} (hD : 0 < D := by decide) (hD' : 0 < D' := by decide)
    (he : j * D = j' * D' := by decide) (h : QI 11092009835083 22301 1825 2400 D 9 j v) : QI 11092009835083 22301 1825 2400 D' 9 j' v := QI_conv hD hD' he h
abbrev q10_12 : QI 11092009835083 22301 1825 2400 (2^10) 9 12 (2,5) := adv 10 11 0 12 (0,0) (2,5) [(0,22302,22301),(1,22302,22301),(2,22302,22301),(3,22302,22301),(4,22302,22301),(5,22302,22301),(6,22302,22301),(7,22302,22301),(8,22302,22301),(9,22302,22301),(10,22078,22301),(11,20238,22188)] q0
abbrev q10_13 : QI 11092009835083 22301 1825 2400 (2^10) 9 13 (6,6) := adv 10 11 12 13 (2,5) (6,6) [(12,18681,21243)] q10_12
abbrev q10_14 : QI 11092009835083 22301 1825 2400 (2^10) 9 14 (5,6) := adv 10 11 13 14 (6,6) (5,6) [(13,17347,20410)] q10_13
abbrev q10_15 : QI 11092009835083 22301 1825 2400 (2^10) 9 15 (6,4) := adv 10 11 14 15 (5,6) (6,4) [(14,16191,19667)] q10_14
abbrev q10_16 : QI 11092009835083 22301 1825 2400 (2^10) 9 16 (6,6) := adv 10 11 15 16 (6,4) (6,6) [(15,15179,19000)] q10_15
abbrev q10_17 : QI 11092009835083 22301 1825 2400 (2^10) 9 17 (3,1) := adv 10 11 16 17 (6,6) (3,1) [(16,14286,18397)] q10_16
abbrev q10_18 : QI 11092009835083 22301 1825 2400 (2^10) 9 18 (6,2) := adv 10 11 17 18 (3,1) (6,2) [(17,13492,17848)] q10_17
abbrev q10_19 : QI 11092009835083 22301 1825 2400 (2^10) 9 19 (7,7) := adv 10 11 18 19 (6,2) (7,7) [(18,12782,17345)] q10_18
abbrev q10_20 : QI 11092009835083 22301 1825 2400 (2^10) 9 20 (8,2) := adv 10 11 19 20 (7,7) (8,2) [(19,12143,16882)] q10_19
abbrev q10_21 : QI 11092009835083 22301 1825 2400 (2^10) 9 21 (8,6) := adv 10 11 20 21 (8,2) (8,6) [(20,11565,16455)] q10_20
abbrev q10_22 : QI 11092009835083 22301 1825 2400 (2^10) 9 22 (2,4) := adv 10 11 21 22 (8,6) (2,4) [(21,11039,16058)] q10_21
abbrev q10_23 : QI 11092009835083 22301 1825 2400 (2^10) 9 23 (2,6) := adv 10 11 22 23 (2,4) (2,6) [(22,10559,15689)] q10_22
abbrev q10_24 : QI 11092009835083 22301 1825 2400 (2^10) 9 24 (6,2) := adv 10 11 23 24 (2,6) (6,2) [(23,10119,15344)] q10_23
abbrev q10_25 : QI 11092009835083 22301 1825 2400 (2^10) 9 25 (5,3) := adv 10 11 24 25 (6,2) (5,3) [(24,9715,15021)] q10_24
abbrev q10_26 : QI 11092009835083 22301 1825 2400 (2^10) 9 26 (0,4) := adv 10 11 25 26 (5,3) (0,4) [(25,9341,14718)] q10_25
abbrev q10_27 : QI 11092009835083 22301 1825 2400 (2^10) 9 27 (4,3) := adv 10 11 26 27 (0,4) (4,3) [(26,8995,14432)] q10_26
abbrev q10_28 : QI 11092009835083 22301 1825 2400 (2^10) 9 28 (4,4) := adv 10 11 27 28 (4,3) (4,4) [(27,8674,14162)] q10_27
abbrev q10_29 : QI 11092009835083 22301 1825 2400 (2^10) 9 29 (4,1) := adv 10 11 28 29 (4,4) (4,1) [(28,8375,13907)] q10_28
abbrev q10_30 : QI 11092009835083 22301 1825 2400 (2^10) 9 30 (0,2) := adv 10 11 29 30 (4,1) (0,2) [(29,8096,13665)] q10_29
abbrev q10_31 : QI 11092009835083 22301 1825 2400 (2^10) 9 31 (4,6) := adv 10 11 30 31 (0,2) (4,6) [(30,7835,13435)] q10_30
abbrev q10_32 : QI 11092009835083 22301 1825 2400 (2^10) 9 32 (3,7) := adv 10 11 31 32 (4,6) (3,7) [(31,7590,13217)] q10_31
abbrev q10_33 : QI 11092009835083 22301 1825 2400 (2^10) 9 33 (6,2) := adv 10 11 32 33 (3,7) (6,2) [(32,7360,13009)] q10_32
abbrev q10_34 : QI 11092009835083 22301 1825 2400 (2^10) 9 34 (7,5) := adv 10 11 33 34 (6,2) (7,5) [(33,7143,12810)] q10_33
abbrev q10_35 : QI 11092009835083 22301 1825 2400 (2^10) 9 35 (7,0) := adv 10 11 34 35 (7,5) (7,0) [(34,6939,12620)] q10_34
abbrev q10_36 : QI 11092009835083 22301 1825 2400 (2^10) 9 36 (4,6) := adv 10 11 35 36 (7,0) (4,6) [(35,6747,12439)] q10_35
abbrev q10_37 : QI 11092009835083 22301 1825 2400 (2^10) 9 37 (8,2) := adv 10 11 36 37 (4,6) (8,2) [(36,6564,12265)] q10_36
abbrev q10_38 : QI 11092009835083 22301 1825 2400 (2^10) 9 38 (3,2) := adv 10 11 37 38 (8,2) (3,2) [(37,6391,12098)] q10_37
abbrev q10_39 : QI 11092009835083 22301 1825 2400 (2^10) 9 39 (7,7) := adv 10 11 38 39 (3,2) (7,7) [(38,6228,11937)] q10_38
abbrev q10_40 : QI 11092009835083 22301 1825 2400 (2^10) 9 40 (3,3) := adv 10 11 39 40 (7,7) (3,3) [(39,6072,11783)] q10_39
abbrev q10_41 : QI 11092009835083 22301 1825 2400 (2^10) 9 41 (1,3) := adv 10 11 40 41 (3,3) (1,3) [(40,5924,11635)] q10_40
abbrev q10_42 : QI 11092009835083 22301 1825 2400 (2^10) 9 42 (6,3) := adv 10 11 41 42 (1,3) (6,3) [(41,5783,11492)] q10_41
abbrev q10_43 : QI 11092009835083 22301 1825 2400 (2^10) 9 43 (2,0) := adv 10 11 42 43 (6,3) (2,0) [(42,5648,11355)] q10_42
abbrev q10_44 : QI 11092009835083 22301 1825 2400 (2^10) 9 44 (1,0) := adv 10 11 43 44 (2,0) (1,0) [(43,5520,11222)] q10_43
abbrev q10_45 : QI 11092009835083 22301 1825 2400 (2^10) 9 45 (2,6) := adv 10 11 44 45 (1,0) (2,6) [(44,5397,11094)] q10_44
abbrev q10_46 : QI 11092009835083 22301 1825 2400 (2^10) 9 46 (1,2) := adv 10 11 45 46 (2,6) (1,2) [(45,5280,10970)] q10_45
abbrev q10_47 : QI 11092009835083 22301 1825 2400 (2^10) 9 47 (5,6) := adv 10 11 46 47 (1,2) (5,6) [(46,5168,10850)] q10_46
abbrev q10_48 : QI 11092009835083 22301 1825 2400 (2^10) 9 48 (2,0) := adv 10 11 47 48 (5,6) (2,0) [(47,5060,10734)] q10_47
abbrev q10_49 : QI 11092009835083 22301 1825 2400 (2^10) 9 49 (1,3) := adv 10 11 48 49 (2,0) (1,3) [(48,4957,10621)] q10_48
abbrev q10_50 : QI 11092009835083 22301 1825 2400 (2^10) 9 50 (8,5) := adv 10 11 49 50 (1,3) (8,5) [(49,4858,10512)] q10_49
abbrev q10_51 : QI 11092009835083 22301 1825 2400 (2^10) 9 51 (3,7) := adv 10 11 50 51 (8,5) (3,7) [(50,4762,10407)] q10_50
abbrev q10_52 : QI 11092009835083 22301 1825 2400 (2^10) 9 52 (3,8) := adv 10 11 51 52 (3,7) (3,8) [(51,4671,10304)] q10_51
abbrev q10_53 : QI 11092009835083 22301 1825 2400 (2^10) 9 53 (5,3) := adv 10 11 52 53 (3,8) (5,3) [(52,4583,10205)] q10_52
abbrev q10_54 : QI 11092009835083 22301 1825 2400 (2^10) 9 54 (0,1) := adv 10 11 53 54 (5,3) (0,1) [(53,4498,10108)] q10_53
abbrev q10_55 : QI 11092009835083 22301 1825 2400 (2^10) 9 55 (4,3) := adv 10 11 54 55 (0,1) (4,3) [(54,4416,10014)] q10_54
abbrev q10_56 : QI 11092009835083 22301 1825 2400 (2^10) 9 56 (5,2) := adv 10 11 55 56 (4,3) (5,2) [(55,4337,9922)] q10_55
abbrev q10_57 : QI 11092009835083 22301 1825 2400 (2^10) 9 57 (0,6) := adv 10 11 56 57 (5,2) (0,6) [(56,4261,9833)] q10_56
abbrev q10_58 : QI 11092009835083 22301 1825 2400 (2^10) 9 58 (4,7) := adv 10 11 57 58 (0,6) (4,7) [(57,4188,9747)] q10_57
abbrev q10_59 : QI 11092009835083 22301 1825 2400 (2^10) 9 59 (8,0) := adv 10 11 58 59 (4,7) (8,0) [(58,4117,9662)] q10_58
abbrev q10_60 : QI 11092009835083 22301 1825 2400 (2^10) 9 60 (2,7) := adv 10 11 59 60 (8,0) (2,7) [(59,4048,9580)] q10_59
abbrev q10_62 : QI 11092009835083 22301 1825 2400 (2^10) 9 62 (6,2) := adv 10 11 60 62 (2,7) (6,2) [(60,3982,9500),(61,3918,9422)] q10_60
abbrev q10_64 : QI 11092009835083 22301 1825 2400 (2^10) 9 64 (6,1) := adv 10 11 62 64 (6,2) (6,1) [(62,3855,9345),(63,3795,9271)] q10_62
abbrev q10_66 : QI 11092009835083 22301 1825 2400 (2^10) 9 66 (2,5) := adv 10 11 64 66 (6,1) (2,5) [(64,3737,9198),(65,3680,9127)] q10_64
abbrev q10_68 : QI 11092009835083 22301 1825 2400 (2^10) 9 68 (3,4) := adv 10 11 66 68 (2,5) (3,4) [(66,3625,9058),(67,3572,8990)] q10_66
abbrev q10_70 : QI 11092009835083 22301 1825 2400 (2^10) 9 70 (0,6) := adv 10 11 68 70 (3,4) (0,6) [(68,3520,8924),(69,3470,8859)] q10_68
abbrev q10_72 : QI 11092009835083 22301 1825 2400 (2^10) 9 72 (0,5) := adv 10 11 70 72 (0,6) (0,5) [(70,3421,8795),(71,3374,8733)] q10_70
abbrev q10_74 : QI 11092009835083 22301 1825 2400 (2^10) 9 74 (0,1) := adv 10 11 72 74 (0,5) (0,1) [(72,3327,8672),(73,3282,8612)] q10_72
abbrev q10_76 : QI 11092009835083 22301 1825 2400 (2^10) 9 76 (3,8) := adv 10 11 74 76 (0,1) (3,8) [(74,3239,8554),(75,3196,8497)] q10_74
abbrev q10_78 : QI 11092009835083 22301 1825 2400 (2^10) 9 78 (5,8) := adv 10 11 76 78 (3,8) (5,8) [(76,3155,8441),(77,3114,8386)] q10_76
abbrev q10_80 : QI 11092009835083 22301 1825 2400 (2^10) 9 80 (0,6) := adv 10 11 78 80 (5,8) (0,6) [(78,3075,8332),(79,3036,8279)] q10_78
abbrev q10_83 : QI 11092009835083 22301 1825 2400 (2^10) 9 83 (1,3) := adv 10 11 80 83 (0,6) (1,3) [(80,2999,8227),(81,2962,8176),(82,2927,8126)] q10_80
abbrev q10_86 : QI 11092009835083 22301 1825 2400 (2^10) 9 86 (5,7) := adv 10 11 83 86 (1,3) (5,7) [(83,2892,8077),(84,2858,8029),(85,2824,7981)] q10_83
abbrev q10_89 : QI 11092009835083 22301 1825 2400 (2^10) 9 89 (8,7) := adv 10 11 86 89 (5,7) (8,7) [(86,2792,7935),(87,2760,7889),(88,2729,7844)] q10_86
abbrev q10_92 : QI 11092009835083 22301 1825 2400 (2^10) 9 92 (8,4) := adv 10 11 89 92 (8,7) (8,4) [(89,2699,7800),(90,2669,7756),(91,2640,7714)] q10_89
abbrev q10_95 : QI 11092009835083 22301 1825 2400 (2^10) 9 95 (8,3) := adv 10 11 92 95 (8,4) (8,3) [(92,2612,7672),(93,2584,7630),(94,2557,7590)] q10_92
abbrev q10_98 : QI 11092009835083 22301 1825 2400 (2^10) 9 98 (6,6) := adv 10 11 95 98 (8,3) (6,6) [(95,2530,7550),(96,2504,7510),(97,2479,7471)] q10_95
abbrev q10_102 : QI 11092009835083 22301 1825 2400 (2^10) 9 102 (3,7) := adv 10 11 98 102 (6,6) (3,7) [(98,2454,7433),(99,2429,7395),(100,2405,7358),(101,2381,7322)] q10_98
abbrev q10_106 : QI 11092009835083 22301 1825 2400 (2^10) 9 106 (6,1) := adv 10 11 102 106 (3,7) (6,1) [(102,2358,7286),(103,2336,7250),(104,2313,7215),(105,2292,7181)] q10_102
abbrev q10_110 : QI 11092009835083 22301 1825 2400 (2^10) 9 110 (4,0) := adv 10 11 106 110 (6,1) (4,0) [(106,2270,7147),(107,2249,7114),(108,2229,7081),(109,2208,7048)] q10_106
abbrev q10_114 : QI 11092009835083 22301 1825 2400 (2^10) 9 114 (4,2) := adv 10 11 110 114 (4,0) (4,2) [(110,2188,7016),(111,2169,6984),(112,2150,6953),(113,2131,6922)] q10_110
abbrev q10_118 : QI 11092009835083 22301 1825 2400 (2^10) 9 118 (6,4) := adv 10 11 114 118 (4,2) (6,4) [(114,2112,6892),(115,2094,6862),(116,2076,6832),(117,2059,6803)] q10_114
abbrev q10_123 : QI 11092009835083 22301 1825 2400 (2^10) 9 123 (6,8) := adv 10 11 118 123 (6,4) (6,8) [(118,2041,6774),(119,2024,6745),(120,2008,6717),(121,1991,6689),(122,1975,6662)] q10_118
abbrev q10_128 : QI 11092009835083 22301 1825 2400 (2^10) 9 128 (0,7) := adv 10 11 123 128 (6,8) (0,7) [(123,1959,6635),(124,1943,6608),(125,1928,6581),(126,1913,6555),(127,1898,6529)] q10_123
theorem c12_32 : QI 11092009835083 22301 1825 2400 (2^12) 9 32 (0,7) := cv (h := q10_128)
abbrev q12_33 : QI 11092009835083 22301 1825 2400 (2^12) 9 33 (6,1) := adv 12 13 32 33 (0,7) (6,1) [(32,1840,6504)] c12_32
abbrev q12_34 : QI 11092009835083 22301 1825 2400 (2^12) 9 34 (4,4) := adv 12 13 33 34 (6,1) (4,4) [(33,1825,6404)] q12_33
abbrev q12_35 : QI 11092009835083 22301 1825 2400 (2^12) 9 35 (2,7) := adv 12 13 34 35 (4,4) (2,7) [(34,1825,6310)] q12_34
abbrev q12_36 : QI 11092009835083 22301 1825 2400 (2^12) 9 36 (6,7) := adv 12 13 35 36 (2,7) (6,7) [(35,1825,6219)] q12_35
abbrev q12_37 : QI 11092009835083 22301 1825 2400 (2^12) 9 37 (8,2) := adv 12 13 36 37 (6,7) (8,2) [(36,1825,6132)] q12_36
abbrev q12_39 : QI 11092009835083 22301 1825 2400 (2^12) 9 39 (3,3) := adv 12 13 37 39 (8,2) (3,3) [(37,1825,6048),(38,1825,5968)] q12_37
abbrev q12_41 : QI 11092009835083 22301 1825 2400 (2^12) 9 41 (6,6) := adv 12 13 39 41 (3,3) (6,6) [(39,1825,5891),(40,1825,5817)] q12_39
abbrev q12_43 : QI 11092009835083 22301 1825 2400 (2^12) 9 43 (6,6) := adv 12 13 41 43 (6,6) (6,6) [(41,1825,5746),(42,1825,5677)] q12_41
abbrev q12_45 : QI 11092009835083 22301 1825 2400 (2^12) 9 45 (7,1) := adv 12 13 43 45 (6,6) (7,1) [(43,1825,5610),(44,1825,5546)] q12_43
abbrev q12_48 : QI 11092009835083 22301 1825 2400 (2^12) 9 48 (3,2) := adv 12 13 45 48 (7,1) (3,2) [(45,1825,5484),(46,1825,5424),(47,1825,5366)] q12_45
abbrev q12_51 : QI 11092009835083 22301 1825 2400 (2^12) 9 51 (0,1) := adv 12 13 48 51 (3,2) (0,1) [(48,1825,5310),(49,1825,5256),(50,1825,5203)] q12_48
abbrev q12_55 : QI 11092009835083 22301 1825 2400 (2^12) 9 55 (6,1) := adv 12 13 51 55 (0,1) (6,1) [(51,1825,5152),(52,1825,5102),(53,1825,5053),(54,1825,5006)] q12_51
abbrev q12_60 : QI 11092009835083 22301 1825 2400 (2^12) 9 60 (0,3) := adv 12 13 55 60 (6,1) (0,3) [(55,1825,4961),(56,1825,4916),(57,1825,4873),(58,1825,4831),(59,1825,4790)] q12_55
abbrev q12_66 : QI 11092009835083 22301 1825 2400 (2^12) 9 66 (4,8) := adv 12 13 60 66 (0,3) (4,8) [(60,1825,4749),(61,1825,4710),(62,1825,4672),(63,1825,4635),(64,1825,4599),(65,1825,4563)] q12_60
abbrev q12_68 : QI 11092009835083 22301 1825 2400 (2^12) 9 68 (7,7) := adv 12 13 66 68 (4,8) (7,7) [(66,1825,4528),(67,1825,4494)] q12_66
theorem c13_34 : QI 11092009835083 22301 1825 2400 (2^13) 9 34 (7,7) := cv (h := q12_68)
abbrev q13_38 : QI 11092009835083 22301 1825 2400 (2^13) 9 38 (4,7) := adv 13 14 34 38 (7,7) (4,7) [(34,1825,4461),(35,1825,4397),(36,1825,4336),(37,1825,4277)] c13_34
abbrev q13_44 : QI 11092009835083 22301 1825 2400 (2^13) 9 44 (5,7) := adv 13 14 38 44 (4,7) (5,7) [(38,1825,4220),(39,1825,4165),(40,1825,4113),(41,1825,4063),(42,1825,4014),(43,1825,3967)] q13_38
abbrev q13_52 : QI 11092009835083 22301 1825 2400 (2^13) 9 52 (6,3) := adv 13 14 44 52 (5,7) (6,3) [(44,1825,3922),(45,1825,3878),(46,1825,3835),(47,1825,3794),(48,1825,3755),(49,1825,3716),(50,1825,3679),(51,1825,3642)] q13_44
abbrev q13_60 : QI 11092009835083 22301 1825 2400 (2^13) 9 60 (0,3) := adv 13 14 52 60 (6,3) (0,3) [(52,1825,3607),(53,1825,3573),(54,1825,3540),(55,1825,3507),(56,1825,3476),(57,1825,3445),(58,1825,3415),(59,1825,3386)] q13_52
abbrev q13_68 : QI 11092009835083 22301 1825 2400 (2^13) 9 68 (0,4) := adv 13 14 60 68 (0,3) (0,4) [(60,1825,3358),(61,1825,3330),(62,1825,3303),(63,1825,3277),(64,1825,3251),(65,1825,3226),(66,1825,3202),(67,1825,3178)] q13_60
abbrev q13_76 : QI 11092009835083 22301 1825 2400 (2^13) 9 76 (6,5) := adv 13 14 68 76 (0,4) (6,5) [(68,1825,3154),(69,1825,3131),(70,1825,3109),(71,1825,3087),(72,1825,3065),(73,1825,3044),(74,1825,3024),(75,1825,3003)] q13_68
abbrev q13_82 : QI 11092009835083 22301 1825 2400 (2^13) 9 82 (0,7) := adv 13 14 76 82 (6,5) (0,7) [(76,1825,2984),(77,1825,2964),(78,1825,2945),(79,1825,2926),(80,1825,2908),(81,1825,2890)] q13_76
theorem c14_41 : QI 11092009835083 22301 1825 2400 (2^14) 9 41 (0,7) := cv (h := q13_82)
abbrev q14_49 : QI 11092009835083 22301 1825 2400 (2^14) 9 49 (0,4) := adv 14 15 41 49 (0,7) (0,4) [(41,1825,2872),(42,1825,2838),(43,1825,2805),(44,1825,2773),(45,1825,2742),(46,1825,2712),(47,1825,2683),(48,1825,2655)] c14_41
abbrev q14_57 : QI 11092009835083 22301 1825 2400 (2^14) 9 57 (0,7) := adv 14 15 49 57 (0,4) (0,7) [(49,1825,2627),(50,1825,2601),(51,1825,2575),(52,1825,2550),(53,1825,2526),(54,1825,2503),(55,1825,2480),(56,1825,2458)] q14_49
abbrev q14_65 : QI 11092009835083 22301 1825 2400 (2^14) 9 65 (6,2) := adv 14 15 57 65 (0,7) (6,2) [(57,1825,2436),(58,1825,2415),(59,1825,2394),(60,1825,2374),(61,1825,2355),(62,1825,2336),(63,1825,2317),(64,1825,2299)] q14_57
abbrev q14_73 : QI 11092009835083 22301 1825 2400 (2^14) 9 73 (4,3) := adv 14 15 65 73 (6,2) (4,3) [(65,1825,2281),(66,1825,2264),(67,1825,2247),(68,1825,2230),(69,1825,2214),(70,1825,2198),(71,1825,2182),(72,1825,2167)] q14_65
abbrev q14_81 : QI 11092009835083 22301 1825 2400 (2^14) 9 81 (8,7) := adv 14 15 73 81 (4,3) (8,7) [(73,1825,2152),(74,1825,2138),(75,1825,2123),(76,1825,2109),(77,1825,2096),(78,1825,2082),(79,1825,2069),(80,1825,2056)] q14_73
abbrev q14_89 : QI 11092009835083 22301 1825 2400 (2^14) 9 89 (6,4) := adv 14 15 81 89 (8,7) (6,4) [(81,1825,2043),(82,1825,2031),(83,1825,2018),(84,1825,2006),(85,1825,1995),(86,1825,1983),(87,1825,1972),(88,1825,1960)] q14_81
abbrev q14_97 : QI 11092009835083 22301 1825 2400 (2^14) 9 97 (5,1) := adv 14 15 89 97 (6,4) (5,1) [(89,1825,1949),(90,1825,1938),(91,1825,1928),(92,1825,1917),(93,1825,1907),(94,1825,1897),(95,1825,1887),(96,1825,1877)] q14_89
abbrev q14_102 : QI 11092009835083 22301 1825 2400 (2^14) 9 102 (5,0) := adv 14 15 97 102 (5,1) (5,0) [(97,1825,1867),(98,1825,1858),(99,1825,1848),(100,1825,1839),(101,1825,1830)] q14_97
theorem qfin : C 1632 (5,0) := cv (h := q14_102)
end H2EI1
end

section
open Finset
namespace H2EasyIFinal
open H2EasyI H2Phi H2SegT H2Lmo
theorem rank_sum (f : ℕ → ℤ) (S : Finset ℕ) :
    ∑ r ∈ S, f ((S.filter (fun q => r < q)).card) = ∑ k ∈ range S.card, f k := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ, add_comm]
    have h1 : ((insert a s).filter (fun q => a < q)).card = s.card := by
      rw [filter_insert, if_neg (lt_irrefl a)]
      congr 1; exact filter_true_of_mem (fun q hq => hlt q hq)
    have h2 : ∀ r ∈ s, ((insert a s).filter (fun q => r < q)).card = (s.filter (fun q => r < q)).card := by
      intro r hr; rw [filter_insert, if_neg (by have := hlt r hr; omega)]
    rw [sum_congr rfl (fun r hr => by rw [h2 r hr]), ih, h1]
theorem catI {x y Re ke : ℕ} (hRe2 : 2 ≤ Re) (hRey : Re ≤ y) (hsmall : y ≤ Re ^ 2) (hx3 : y ^ 3 ≤ x)
    (hx4 : x ≤ Re ^ 4) (hke : 3 ≤ ke) (hkey : ke ≤ y) (hw : x / Re / Re < ke ^ 2) :
    ∑ r ∈ Sset Re y, Inner r (y + 1) y x =
      -(∑ r ∈ Sset Re y, ∑ p ∈ Pset r y, (Fc ke (tt x r p) : ℤ)) -
      ∑ k ∈ range (Sset Re y).card,
        (k : ℤ) * ((k : ℤ) + Nat.primeCounting (ke - 1) + 1 - Nat.primeCounting y) := by
  have hlev : ∀ r ∈ Sset Re y, Inner r (y + 1) y x =
      -(∑ p ∈ Pset r y, (Fc ke (tt x r p) : ℤ)) -
        ((Pset r y).card : ℤ) * (Nat.primeCounting (ke - 1) - Nat.primeCounting (r - 1)) := by
    intro r hr
    simp only [Sset, mem_filter, mem_Icc] at hr
    obtain ⟨⟨h1, h2⟩, hrp⟩ := hr
    rw [H2PrimeLevels.inner_easy hrp.two_le h2 (le_trans hsmall (Nat.pow_le_pow_left h1 2)) hx3
      (le_trans hx4 (Nat.pow_le_pow_left h1 4))]
    have hterm : ∀ p ∈ Pset r y, (1 + (Nat.primeCounting (x / (p * r)) : ℤ) - Nat.primeCounting (r - 1)) =
        (Fc ke (tt x r p) : ℤ) + (Nat.primeCounting (ke - 1) - Nat.primeCounting (r - 1)) := by
      intro p hp
      simp only [Pset, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨hrp', hpy⟩, hpp⟩ := hp
      have hwd : x / (p * r) = x / r / p := by rw [Nat.div_div_eq_div_mul, mul_comm]
      have hlow : ke ≤ x / (p * r) + 1 := by
        have : y ≤ x / (p * r) := (Nat.le_div_iff_mul_le (Nat.mul_pos hpp.pos hrp.pos)).mpr (by
          calc y * (p * r) ≤ y * (y * y) := by gcongr <;> omega
            _ = y ^ 3 := by ring
            _ ≤ x := hx3)
        omega
      have hhigh : x / (p * r) < ke ^ 2 := by
        rw [hwd]
        exact lt_of_le_of_lt (le_trans (Nat.div_le_div_right (Nat.div_le_div_left h1 (by omega)))
          (Nat.div_le_div_left (by omega : Re ≤ p) (by omega))) hw
      have he := phi_easy (by omega : 2 ≤ ke) hhigh hlow
      rw [phi_Fc hke, hwd] at he
      have he' := congrArg (fun n : ℕ => (n : ℤ)) he
      push_cast at he'
      unfold tt
      rw [hwd]
      linarith
    show -∑ p ∈ Pset r y, _ = _
    rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl hlev, sum_sub_distrib, ← sum_neg_distrib]
  congr 1
  have hrank : ∀ r ∈ Sset Re y, (Pset r y).card = ((Sset Re y).filter (fun q => r < q)).card ∧
      Nat.primeCounting (r - 1) + 1 + (Pset r y).card = Nat.primeCounting y := by
    intro r hr
    simp only [Sset, mem_filter, mem_Icc] at hr
    obtain ⟨⟨h1, h2⟩, hrp⟩ := hr
    constructor
    · congr 1; ext q; simp only [Pset, Sset, mem_filter, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨⟨by omega, b⟩, c⟩, a⟩
      · rintro ⟨⟨⟨_, b⟩, c⟩, a⟩; exact ⟨⟨a, b⟩, c⟩
    · have h3 := H2Rank.pi_sub_one (y := r) (p := y + 1) (by omega)
      have h4 := H2Rank.pi_sub_one (y := r - 1) (p := r + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h3 h4
      rw [show r - 1 + 1 = r by omega] at h4
      have h5' : (Ico r (r + 1)).filter Nat.Prime = {r} := by
        ext q; simp only [mem_filter, mem_Ico, mem_singleton]
        constructor
        · rintro ⟨h, _⟩; omega
        · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, hrp⟩
      have h5 : ((Ico r (r + 1)).filter Nat.Prime).card = 1 := by rw [h5']; simp
      have h6 : (Pset r y).card = ((Ico (r + 1) (y + 1)).filter Nat.Prime).card := by
        congr 1; ext q; simp [Pset, mem_Ioc, mem_Ico]
      omega
  have := rank_sum (fun k => (k : ℤ) * ((k : ℤ) + Nat.primeCounting (ke - 1) + 1 - Nat.primeCounting y))
    (Sset Re y)
  rw [← this]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hc, hp⟩ := hrank r hr
  rw [← hc]
  have : (Nat.primeCounting (r - 1) : ℤ) = Nat.primeCounting y - 1 - (Pset r y).card := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hp; push_cast at this; linarith
  rw [this]; ring
end H2EasyIFinal
end

section
open Finset H2EasyI H2EasyIFinal H2TargetOrd H2TargetRank H2Lmo H2SegT
namespace H2CatI1
theorem sq_sum (m : ℕ) (a b : ℤ) :
    6 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + a + 1 - b) =
      ((m : ℤ) - 1) * m * (2 * m - 1) + 3 * (a + 1 - b) * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
set_option maxRecDepth 100000 in
def size1824 : (primes 1824).length = 281 := by decide +kernel
theorem pi1824 : Nat.primeCounting 1824 = 281 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size1824
theorem card_S : (Sset 1825 22301).card = 2217 := by
  have h1 : Sset 1825 22301 = Nat.primesLE 22301 \ Nat.primesLE 1824 := by
    ext p; simp only [Sset, mem_filter, mem_Icc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hsub : Nat.primesLE 1824 ⊆ Nat.primesLE 22301 := Nat.primesLE_mono (by decide)
  rw [h1, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, pi22301, pi1824]
theorem catI_res : (∑ r ∈ Sset 1825 22301, Inner r (22301 + 1) 22301 11092009835083) % 9 = 7 := by
  have hU := QI_final H2EI1.qfin (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 11092009835083 / r / p ≤ 11092009835083 / 1825 / 1825 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (11092009835083 / r / p + 1) / 2 ≤ 1665154 := by
      have h2 : 11092009835083 / 1825 / 1825 = 3330308 := by decide
      omega
    omega)
  have hc := catI (x := 11092009835083) (y := 22301) (Re := 1825) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [card_S, show (2400 : ℕ) - 1 = 2399 from rfl, pi2399, pi22301] at hc
  have hq := sq_sum 2217 357 2498
  have hU' := (Int.natCast_modEq_iff (n := 9)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 2217, (k : ℤ) * ((k : ℤ) + 357 + 1 - 2498)) = Q at hc hq
  generalize (∑ r ∈ Sset 1825 22301, ∑ p ∈ Pset r 22301, (Fc 2400 (tt 11092009835083 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H2CatI1
end



section
open H2Phi H2Lmo H2Masks H2Enum H2Glue H2TargetOrd H2Primes
namespace H2Levels
def f2 (z : ℕ) := z
theorem ok2 (z : ℕ) : f2 z = Φ z 2 := (phi_le_two z 2 (by decide)).symm
def f3 (z : ℕ) := Nat.sub (f2 z) (f2 (Nat.div z 2))
theorem ok3 (z : ℕ) : f3 z = Φ z 3 := by
  have h := phi_succ_of_prime (p := 2) (by decide) z
  unfold f3
  rw [ok2, ok2]
  change Φ z 2 - Φ (z / 2) 2 = Φ z 3
  rw [← h, Nat.add_sub_cancel]
def f5 (z : ℕ) := Nat.sub (f3 z) (f3 (Nat.div z 3))
theorem ok5 (z : ℕ) : f5 z = Φ z 5 := by
  have h := phi_succ_of_prime (p := 3) (by decide) z
  rw [← phi_succ_of_not_prime (k := 4) (by decide) z] at h
  unfold f5
  rw [ok3, ok3]
  change Φ z 3 - Φ (z / 3) 3 = Φ z 5
  rw [← h, Nat.add_sub_cancel]
def f7 (z : ℕ) := Nat.sub (f5 z) (f5 (Nat.div z 5))
theorem ok7 (z : ℕ) : f7 z = Φ z 7 := by
  have h := phi_succ_of_prime (p := 5) (by decide) z
  rw [← phi_succ_of_not_prime (k := 6) (by decide) z] at h
  unfold f7
  rw [ok5, ok5]
  change Φ z 5 - Φ (z / 5) 5 = Φ z 7
  rw [← h, Nat.add_sub_cancel]
def f11 (z : ℕ) := Nat.sub (f7 z) (f7 (Nat.div z 7))
theorem ok11 (z : ℕ) : f11 z = Φ z 11 := by
  have h := phi_succ_of_prime (p := 7) (by decide) z
  rw [← phi_succ_of_not_prime (k := 8) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 9) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 10) (by decide) z] at h
  unfold f11
  rw [ok7, ok7]
  change Φ z 7 - Φ (z / 7) 7 = Φ z 11
  rw [← h, Nat.add_sub_cancel]
def f13 (z : ℕ) := Nat.sub (f11 z) (f11 (Nat.div z 11))
theorem ok13 (z : ℕ) : f13 z = Φ z 13 := by
  have h := phi_succ_of_prime (p := 11) (by decide) z
  rw [← phi_succ_of_not_prime (k := 12) (by decide) z] at h
  unfold f13
  rw [ok11, ok11]
  change Φ z 11 - Φ (z / 11) 11 = Φ z 13
  rw [← h, Nat.add_sub_cancel]
noncomputable def leafSum (x y s r : ℕ) (f : ℕ → ℕ) (mask : ℕ) :=
  lsum (fun n => f (Nat.div x (Nat.mul n r)))
    (enumAcc 15 (leafMask mask (roughMask (y+1) ((primes y).filter (· ≤ r))) r y)
      (y/r+1) [])
theorem level {x y s r : ℕ} (ha : 177 ≤ y+1) (hb : y ≤ 31110)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hr : r.Prime) (hry : r ≤ y)
    (f : ℕ → ℕ) (hf : ∀ z, f z = Φ z r) (M : ℕ) :
    Inner r (y+1) y x ≡
      (leafSum x y s r f (posMask y s (primes y)) : ℤ) -
      (leafSum x y s r f (negMask y s (primes y)) : ℤ) [ZMOD M] := by
  unfold leafSum
  rw [lsum_cast, lsum_cast]
  exact inner_eq (primes_ok ha hb) hs (by norm_num; omega) hr hry _
    (fun n _ _ => by rw [hf]; rfl)
set_option maxRecDepth 100000 in
def v1P2 : leafSum 11092009835083 22301 148 2 f2 (posMask 22301 148 (primes 22301)) = 777224482725 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N2 : leafSum 11092009835083 22301 148 2 f2 (negMask 22301 148 (primes 22301)) = 780416430091 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_2 : Inner 2 (22301+1) 22301 11092009835083 ≡ 5 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 9
  rw [v1P2, v1N2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P3 : leafSum 11092009835083 22301 148 3 f3 (posMask 22301 148 (primes 22301)) = 305908348014 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N3 : leafSum 11092009835083 22301 148 3 f3 (negMask 22301 148 (primes 22301)) = 312130305688 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_3 : Inner 3 (22301+1) 22301 11092009835083 ≡ 5 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 9
  rw [v1P3, v1N3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P5 : leafSum 11092009835083 22301 148 5 f5 (posMask 22301 148 (primes 22301)) = 146390138117 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N5 : leafSum 11092009835083 22301 148 5 f5 (negMask 22301 148 (primes 22301)) = 154914850101 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_5 : Inner 5 (22301+1) 22301 11092009835083 ≡ 5 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 9
  rw [v1P5, v1N5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P7 : leafSum 11092009835083 22301 148 7 f7 (posMask 22301 148 (primes 22301)) = 83935607814 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N7 : leafSum 11092009835083 22301 148 7 f7 (negMask 22301 148 (primes 22301)) = 98178476116 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_7 : Inner 7 (22301+1) 22301 11092009835083 ≡ 5 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 9
  rw [v1P7, v1N7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P11 : leafSum 11092009835083 22301 148 11 f11 (posMask 22301 148 (primes 22301)) = 48109583085 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N11 : leafSum 11092009835083 22301 148 11 f11 (negMask 22301 148 (primes 22301)) = 64239195508 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_11 : Inner 11 (22301+1) 22301 11092009835083 ≡ 8 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 9
  rw [v1P11, v1N11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P13 : leafSum 11092009835083 22301 148 13 f13 (posMask 22301 148 (primes 22301)) = 33640418430 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N13 : leafSum 11092009835083 22301 148 13 f13 (negMask 22301 148 (primes 22301)) = 52345184690 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_13 : Inner 13 (22301+1) 22301 11092009835083 ≡ 7 [ZMOD 9] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 9
  rw [v1P13, v1N13] at h
  exact h.trans (by decide)
end H2Levels
end

section
open H2Blocks H2P2 H2TargetRank H2WheelF H2FL
namespace H2P2Target1
abbrev C := Q 11092009835083 22302 3330467 262144 9
theorem q0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (5:ℤ) ≡ (Nat.primeCounting 22301 : ℤ) [ZMOD 9] := by rw [pi22301]; decide
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 5 ≤ t ∧ t ≤ 31111 := by decide)
    (ht : t = 22302 ∨ (t ≤ 22302 ∧ 22302 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (evalM 11092009835083 22302 3330467 9 6 5 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  run_okFL (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide) (by decide) ht
    (by decide) (by decide) (by decide) cut (by decide) (by decide) h ((evalM_eq 11092009835083 22302 3330467 9 6 5 (filt t FL) (filt 2400 FL)) ▸ he)
abbrev q1 : C 1 (6,0) := advance 0 1 22302 (0,0) (6,0) q0
abbrev q3 : C 3 (5,0) := advance 1 2 3072 (6,0) (5,0) q1
abbrev q5 : C 5 (0,0) := advance 3 2 3072 (5,0) (0,0) q3
abbrev q7 : C 7 (5,6) := advance 5 2 3072 (0,0) (5,6) q5
abbrev q9 : C 9 (8,6) := advance 7 2 3072 (5,6) (8,6) q7
abbrev q11 : C 11 (3,1) := advance 9 2 3072 (8,6) (3,1) q9
abbrev q13 : C 13 (0,3) := advance 11 2 3072 (3,1) (0,3) q11
abbrev q15 : C 15 (5,4) := advance 13 2 3072 (0,3) (5,4) q13
abbrev q17 : C 17 (6,1) := advance 15 2 3072 (5,4) (6,1) q15
abbrev q19 : C 19 (2,2) := advance 17 2 4352 (6,1) (2,2) q17
abbrev q21 : C 21 (5,1) := advance 19 2 4352 (2,2) (5,1) q19
abbrev q23 : C 23 (8,5) := advance 21 2 4352 (5,1) (8,5) q21
abbrev q25 : C 25 (8,3) := advance 23 2 4352 (8,5) (8,3) q23
abbrev q27 : C 27 (0,2) := advance 25 2 4352 (8,3) (0,2) q25
abbrev q29 : C 29 (0,4) := advance 27 2 4352 (0,2) (0,4) q27
abbrev q31 : C 31 (7,3) := advance 29 2 4352 (0,4) (7,3) q29
abbrev q33 : C 33 (5,4) := advance 31 2 4352 (7,3) (5,4) q31
abbrev q35 : C 35 (4,1) := advance 33 2 5120 (5,4) (4,1) q33
abbrev q37 : C 37 (3,1) := advance 35 2 5120 (4,1) (3,1) q35
abbrev q39 : C 39 (4,4) := advance 37 2 5120 (3,1) (4,4) q37
abbrev q41 : C 41 (0,6) := advance 39 2 5120 (4,4) (0,6) q39
abbrev q43 : C 43 (0,6) := advance 41 2 5120 (0,6) (0,6) q41
abbrev q45 : C 45 (5,0) := advance 43 2 5120 (0,6) (5,0) q43
abbrev q47 : C 47 (6,4) := advance 45 2 5120 (5,0) (6,4) q45
abbrev q49 : C 49 (4,5) := advance 47 2 5120 (6,4) (4,5) q47
abbrev q51 : C 51 (0,1) := advance 49 2 5888 (4,5) (0,1) q49
abbrev q53 : C 53 (1,6) := advance 51 2 5888 (0,1) (1,6) q51
abbrev q55 : C 55 (4,4) := advance 53 2 5888 (1,6) (4,4) q53
abbrev q57 : C 57 (1,8) := advance 55 2 5888 (4,4) (1,8) q55
abbrev q59 : C 59 (1,1) := advance 57 2 5888 (1,8) (1,1) q57
abbrev q61 : C 61 (0,2) := advance 59 2 5888 (1,1) (0,2) q59
abbrev q63 : C 63 (7,6) := advance 61 2 5888 (0,2) (7,6) q61
abbrev q65 : C 65 (8,7) := advance 63 2 5888 (7,6) (8,7) q63
abbrev q81 : C 81 (5,8) := advance 65 16 6656 (8,7) (5,8) q65
abbrev q97 : C 97 (5,2) := advance 81 16 7168 (5,8) (5,2) q81
abbrev q113 : C 113 (3,5) := advance 97 16 7936 (5,2) (3,5) q97
abbrev q129 : C 129 (1,8) := advance 113 16 8448 (3,5) (1,8) q113
abbrev q145 : C 145 (3,5) := advance 129 16 8960 (1,8) (3,5) q129
abbrev q161 : C 161 (3,0) := advance 145 16 9216 (3,5) (3,0) q145
abbrev q177 : C 177 (0,7) := advance 161 16 9728 (3,0) (0,7) q161
abbrev q193 : C 193 (5,3) := advance 177 16 10240 (0,7) (5,3) q177
abbrev q209 : C 209 (0,6) := advance 193 16 10496 (5,3) (0,6) q193
abbrev q225 : C 225 (8,0) := advance 209 16 11008 (0,6) (8,0) q209
abbrev q241 : C 241 (5,5) := advance 225 16 11264 (8,0) (5,5) q225
abbrev q257 : C 257 (1,1) := advance 241 16 11776 (5,5) (1,1) q241
abbrev q273 : C 273 (0,1) := advance 257 16 12032 (1,1) (0,1) q257
abbrev q289 : C 289 (5,7) := advance 273 16 12544 (0,1) (5,7) q273
abbrev q305 : C 305 (4,1) := advance 289 16 12800 (5,7) (4,1) q289
abbrev q321 : C 321 (6,8) := advance 305 16 13056 (4,1) (6,8) q305
abbrev q337 : C 337 (1,7) := advance 321 16 13312 (6,8) (1,7) q321
abbrev q353 : C 353 (6,7) := advance 337 16 13824 (1,7) (6,7) q337
abbrev q369 : C 369 (6,0) := advance 353 16 14080 (6,7) (6,0) q353
abbrev q385 : C 385 (2,2) := advance 369 16 14336 (6,0) (2,2) q369
abbrev q401 : C 401 (4,0) := advance 385 16 14592 (2,2) (4,0) q385
abbrev q417 : C 417 (3,7) := advance 401 16 14848 (4,0) (3,7) q401
abbrev q433 : C 433 (1,6) := advance 417 16 15104 (3,7) (1,6) q417
abbrev q449 : C 449 (3,5) := advance 433 16 15360 (1,6) (3,5) q433
abbrev q465 : C 465 (3,0) := advance 449 16 15616 (3,5) (3,0) q449
abbrev q481 : C 481 (8,2) := advance 465 16 16128 (3,0) (8,2) q465
abbrev q497 : C 497 (5,8) := advance 481 16 16384 (8,2) (5,8) q481
abbrev q513 : C 513 (0,6) := advance 497 16 16640 (5,8) (0,6) q497
abbrev q529 : C 529 (2,3) := advance 513 16 16896 (0,6) (2,3) q513
abbrev q545 : C 545 (1,0) := advance 529 16 17152 (2,3) (1,0) q529
abbrev q561 : C 561 (3,2) := advance 545 16 17152 (1,0) (3,2) q545
abbrev q577 : C 577 (1,8) := advance 561 16 17408 (3,2) (1,8) q561
abbrev q593 : C 593 (5,0) := advance 577 16 17664 (1,8) (5,0) q577
abbrev q609 : C 609 (0,8) := advance 593 16 17920 (5,0) (0,8) q593
abbrev q625 : C 625 (8,1) := advance 609 16 18176 (0,8) (8,1) q609
abbrev q641 : C 641 (5,1) := advance 625 16 18432 (8,1) (5,1) q625
abbrev q657 : C 657 (5,8) := advance 641 16 18688 (5,1) (5,8) q641
abbrev q673 : C 673 (0,3) := advance 657 16 18944 (5,8) (0,3) q657
abbrev q689 : C 689 (3,4) := advance 673 16 19200 (0,3) (3,4) q673
abbrev q705 : C 705 (4,2) := advance 689 16 19456 (3,4) (4,2) q689
abbrev q721 : C 721 (5,7) := advance 705 16 19456 (4,2) (5,7) q705
abbrev q737 : C 737 (2,1) := advance 721 16 19712 (5,7) (2,1) q721
abbrev q753 : C 753 (7,2) := advance 737 16 19968 (2,1) (7,2) q737
abbrev q769 : C 769 (1,5) := advance 753 16 20224 (7,2) (1,5) q753
abbrev q785 : C 785 (5,4) := advance 769 16 20480 (1,5) (5,4) q769
abbrev q801 : C 801 (0,8) := advance 785 16 20736 (5,4) (0,8) q785
abbrev q817 : C 817 (3,6) := advance 801 16 20736 (0,8) (3,6) q801
abbrev q833 : C 833 (5,0) := advance 817 16 20992 (3,6) (5,0) q817
abbrev q849 : C 849 (3,7) := advance 833 16 21248 (5,0) (3,7) q833
abbrev q865 : C 865 (6,4) := advance 849 16 21504 (3,7) (6,4) q849
abbrev q881 : C 881 (4,0) := advance 865 16 21504 (6,4) (4,0) q865
abbrev q897 : C 897 (2,7) := advance 881 16 21760 (4,0) (2,7) q881
abbrev q913 : C 913 (1,4) := advance 897 16 22016 (2,7) (1,4) q897
abbrev q929 : C 929 (1,6) := advance 913 16 22272 (1,4) (1,6) q913
abbrev q945 : C 945 (2,3) := advance 929 16 22272 (1,6) (2,3) q929
abbrev q949 : C 949 (4,7) := advance 945 4 22302 (2,3) (4,7) q945
end H2P2Target1
end

section
open Finset
namespace H2Phi
theorem pi_assembly {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) :
    Φ x (y + 1) + ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) +
        Nat.primeCounting (K - 1) =
      1 + Nat.primeCounting x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, (1 + Nat.primeCounting (x / p)) := by
  have htel := phi_telescope x (y + 1) K hyK
  have hKx : K ≤ x + 1 := by
    rcases Nat.lt_or_ge (x + 1) K with h | h
    · have : (x + 1) ^ 2 ≤ (K - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · exact h
  have hend := phi_easy h2K hK hKx
  have hterm : ∀ p ∈ (Ico (y + 1) K).filter Nat.Prime,
      Φ (x / p) p + Nat.primeCounting (p - 1) = 1 + Nat.primeCounting (x / p) := by
    intro p hp
    simp only [mem_filter, mem_Ico] at hp
    obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
    have hp2 := hpr.two_le
    apply phi_easy hp2
    · have hcube : x < p ^ 3 := lt_of_lt_of_le hy (Nat.pow_le_pow_left h1 3)
      have := Nat.div_mul_le_self x p
      by_contra hc
      replace hc := Nat.le_of_not_lt hc
      have : p ^ 2 * p ≤ x / p * p := Nat.mul_le_mul_right p hc
      nlinarith
    · have hpk : p ≤ K - 1 := by omega
      have hsq : p * p ≤ x := by nlinarith [Nat.pow_le_pow_left hpk 2]
      have : p ≤ x / p := (Nat.le_div_iff_mul_le (by omega)).mpr hsq
      omega
  rw [← htel]
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib] at hsum
  rw [← hsum]
  omega
end H2Phi
end

section
open Finset
namespace H2Assemble
open H2Phi H2Lmo H2Masks H2Enum H2Primes
theorem master {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) (hy1 : 1 ≤ y) :
    ((1 + Nat.primeCounting x : ℕ) : ℤ) +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) =
      Ord (y + 1) y x - Spec (y + 1) y x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((Nat.primeCounting (p - 1) : ℕ) : ℤ) +
        ((Nat.primeCounting (K - 1) : ℕ) : ℤ) := by
  have h := pi_assembly hK hK2 h2K hy hyK
  have hl := lmo (y + 1) y hy1 x
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at h' ⊢
  rw [← hl]
  linarith
end H2Assemble
end

section
open Finset H2TargetOrd H2TargetRank H2Rank H2Assemble H2Lmo
namespace H2Target
def remaining (x y K : ℕ) : ℤ :=
  Spec (y+1) y x + ∑ p ∈ (Ico (y+1) K).filter Nat.Prime, (Nat.primeCounting (x/p) : ℤ)
theorem rank_identity {x y K : ℕ} (h1 : x < K^2) (h2 : (K-1)^2 ≤ x)
    (h3 : 2 ≤ K) (h4 : x < (y+1)^3) (h5 : y+1 ≤ K) (h6 : 1 ≤ y) :
    (Nat.primeCounting x : ℤ) + remaining x y K =
      Ord (y+1) y x + ((∑ p ∈ (Ico (y+1) K).filter Nat.Prime, Nat.primeCounting (p-1) : ℕ) : ℤ)
      + Nat.primeCounting (K-1) - ((Ico (y+1) K).filter Nat.Prime).card - 1 := by
  have h := master h1 h2 h3 h4 h5 h6
  simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  unfold remaining
  push_cast
  linarith
theorem identity1 : (Nat.primeCounting 11092009835083 : ℤ) + remaining 11092009835083 22301 3330467 = 22341888068 := by
  have hc := pi_sub_one (y := 22301) (p := 3330467) (by decide)
  change Nat.primeCounting 3330466 = Nat.primeCounting 22301 + _ at hc
  rw [pi3330466, pi22301] at hc
  have hn : ((Ico (22301+1) 3330467).filter Nat.Prime).card = 236437 := by omega
  have hr := sum_pi_sub_one 22301 3330467
  rw [hn, pi22301] at hr
  have hr' : (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime, Nat.primeCounting (p-1)) = 28541728892 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord1, hr', hn]
  change _ + _ + (Nat.primeCounting 3330466 : ℤ) - _ - _ = _
  rw [pi3330466]
  decide
theorem finish1 (h : remaining 11092009835083 22301 3330467 % 9 = 7) :
    Nat.primeCounting 11092009835083 % 9 = 7 := by
  have := identity1
  omega
end H2Target
end

section
open Finset H2P2 H2Rank H2Target H2TargetRank H2Lmo
namespace H2P2Target1
theorem quotient : (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime,
    (Nat.primeCounting (11092009835083/p) : ℤ)) % 9 = 0 := by
  have h := p2_final q949 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 11092009835083) hp.1.1 (by decide : 0 < 22302)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 22301) (p := 3330467) (by decide)
  change Nat.primeCounting 3330466 = Nat.primeCounting 22301 + _ at hc
  rw [pi3330466, pi22301] at hc
  have hn : ((Ico (22301+1) 3330467).filter Nat.Prime).card = 236437 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (236437+w) % 9 = 7) : w % 9 = 0 := by omega
  exact drop _ h
theorem finish_spec (h : Spec (22301+1) 22301 11092009835083 % 9 = 7) :
    Nat.primeCounting 11092009835083 % 9 = 7 := by
  apply finish1
  unfold remaining
  have := quotient
  omega
end H2P2Target1
end



section
open Finset H2Lmo H2EasyI H2Levels
namespace H2Finish
def mid (x y Re : ℕ) : ℤ :=
  ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
theorem parts {x y Re : ℕ} (hr : 17 ≤ Re) (hy : Re ≤ y+1) :
    Spec (y+1) y x =
      ∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
      + mid x y Re + ∑ r ∈ Sset Re y, H2Lmo.Inner r (y+1) y x := by
  have h1 : range Re = range 17 ∪ Ico 17 Re := by
    ext n
    simp only [mem_range,mem_union,mem_Ico]
    omega
  have h2 : range (y+1) = range Re ∪ Icc Re y := by
    ext n
    simp only [mem_range,mem_union,mem_Icc]
    omega
  have d1 : Disjoint (range 17) (Ico 17 Re) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Ico.mp hm).1
  have d2 : Disjoint (range Re) (Icc Re y) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Icc.mp hm).1
  unfold Spec mid Sset
  rw [h2, filter_union, sum_union (disjoint_filter_filter d2), h1,
    filter_union, sum_union (disjoint_filter_filter d1)]
theorem small (f : ℕ → ℤ) : ∑ r ∈ (range 17).filter Nat.Prime, f r =
    f 2 + f 3 + f 5 + f 7 + f 11 + f 13 := by
  have h : (range 17).filter Nat.Prime = {2,3,5,7,11,13} := by decide
  rw [h]
  simp [add_assoc]
theorem finish1 (hm : mid 11092009835083 22301 1825 % 9 = 1) :
    Nat.primeCounting 11092009835083 % 9 = 7 := by
  apply H2P2Target1.finish_spec
  have hi := H2CatI1.catI_res
  have hs := (((((inner1_2.add inner1_3).add inner1_5).add inner1_7).add inner1_11).add inner1_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (22301+1) 22301 11092009835083) ≡ 35 [ZMOD 9] :=
    (small (fun r => H2Lmo.Inner r (22301+1) 22301 11092009835083)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ 35 [ZMOD 9]) (h2 : b % 9 = 1) (h3 : c % 9 = 7) :
      (a+b+c) % 9 = 7 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 11092009835083) (y := 22301) (Re := 1825) (by decide) (by decide)]
  exact combine _ _ _ hsm hm hi
end H2Finish
end

section
open H2MiddleChain H2MiddleTotal H2Finish
namespace H2Mid1
theorem middle : mid 11092009835083 22301 1825 % 9 = 1 := by
  have h := finish (x := 11092009835083) (y := 22301) (Re := 1825) (s := 148) (d := 15) (A := 248774656) (M := 9)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans q248774656
theorem endpoint : Nat.primeCounting 11092009835083 % 9 = 7 := H2Finish.finish1 middle
end H2Mid1
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1.H1 := by
  exact H2Mid1.endpoint
