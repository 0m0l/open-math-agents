import OMAReductions.R_oeis_a304331_R1_H2_R1

-- Step oeis-a304331.R1.H2.R1.H1
-- Credit: @KishanBagaria
-- The parent reduction and its three-square sieve are due to @Alewawa.
-- The Fibonacci state modulo 900 repeats after 600 indices. We check the
-- first 31 prefix lengths simultaneously against all three prime squares.
-- For longer prefixes in one period, separate counts modulo 36 and 25
-- give the claimed bound after subtracting at most floor(t/25) + 2 losses.

namespace FibWheel304331

private def nextPair (x : Nat × Nat) : Nat × Nat :=
  (x.2, (x.1 + x.2) % 900)

private def pair : Nat → Nat × Nat
  | 0 => (0, 1)
  | k+1 => nextPair (pair k)

private def keep (n a : Nat) : Bool :=
  n % 4 != a % 4 && n % 9 != a % 9 && n % 25 != a % 25

private def bound (n m : Nat) := if n % 4 == 1 then (m-4)/3 else (m-6)/2
private def periodGain (n : Nat) := if n % 4 == 1 then 200 else 300

private def ticks (n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => ticks n t + (keep n (pair (t+2)).1).toNat

private def valid (n t c : Nat) :=
  (t < 12 || bound n (t+1) < c) && (t != 600 || periodGain n ≤ c)

private def coarse (n a : Nat) : Bool := n % 4 != a % 4 && n % 9 != a % 9
private def loss (n a : Nat) : Bool := n % 25 == a % 25

private def tally (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => tally w t + (w (pair (t+2)).1).toNat

private def scan (w : Nat → Bool) (test : Nat → Nat → Bool) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | steps+1, t, c, a, b =>
    let v := c + (w a).toNat
    test (t+1) v && scan w test steps (t+1) v b ((a+b)%900)

private theorem scan_spec (w : Nat → Bool) (test : Nat → Nat → Bool) (steps t : Nat)
    (hc : scan w test steps t (tally w t) (pair (t+2)).1 (pair (t+2)).2 = true)
    (i : Nat) (hi : t < i) (hu : i ≤ t + steps) : test i (tally w i) = true := by
  induction steps generalizing t with
  | zero => omega
  | succ s ih =>
    simp only [scan, Bool.and_eq_true] at hc
    by_cases hfirst : i = t+1
    · subst i
      exact hc.1
    · apply ih (t+1) hc.2 <;> omega

private def allowance (t : Nat) := t/25+2
private def coarseTest (n t c : Nat) :=
  (t < 32 || bound n (t+1) + allowance t < c) &&
  (t != 600 || periodGain n + allowance t ≤ c)

private theorem pair_period (t : Nat) : pair (t+600) = pair t := by
  induction t with
  | zero =>
    change pair 600 = (0, 1)
    decide +kernel
  | succ t ih =>
    change nextPair (pair (t+600)) = nextPair (pair t)
    rw [ih]

private theorem ticks_period (n t : Nat) : ticks n (t+600) = ticks n t + ticks n 600 := by
  induction t with
  | zero => exact (Nat.zero_add _).symm
  | succ t ih =>
    change ticks n (t+600) + (keep n (pair ((t+2)+600)).1).toNat =
      (ticks n t + (keep n (pair (t+2)).1).toNat) + ticks n 600
    rw [ih, pair_period]
    omega

private theorem ticks_mod (n t : Nat) : ticks (n%900) t = ticks n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [ticks, ih, keep]
    rw [show n%900%4=n%4 by omega, show n%900%9=n%9 by omega,
        show n%900%25=n%25 by omega]

private theorem ticks_eq (n t : Nat) : tally (keep n) t = ticks n t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [tally, ticks, ih]

private theorem count_bound (n t : Nat) :
    tally (coarse n) t ≤ ticks n t + tally (loss n) t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    let a := (pair (t+2)).1
    have hs : (coarse n a).toNat ≤ (keep n a).toNat + (loss n a).toNat := by
      unfold coarse keep loss
      cases (n%4 != a%4) <;> cases (n%9 != a%9) <;>
        cases h : (n%25 == a%25) <;> simp [bne, h]
    simp only [tally, ticks]
    dsimp [a] at hs
    omega

private theorem coarse_cert : ∀ n : Fin 36,
    scan (coarse n.val) (coarseTest n.val) 611 0 0 1 2 = true := by decide +kernel

private theorem loss_cert : ∀ n : Fin 25,
    scan (loss n.val) (fun t c => decide (c ≤ allowance t)) 611 0 0 1 2 = true := by
  decide +kernel

private theorem small_certificate : ∀ n : Fin 900,
    scan (keep n.val) (valid n.val) 31 0 0 1 2 = true := by decide +kernel

private theorem global (cert : ∀ n : Fin 900,
    scan (keep n.val) (valid n.val) 31 0 0 1 2 = true)
    (n m : Nat) (hm : 12 ≤ m) : bound n (m+1) < ticks n m := by
  have window (t : Nat) (ht : 1 ≤ t) (hmax : t ≤ 611) : valid n t (ticks n t) = true := by
    by_cases short : t ≤ 31
    · let r : Fin 900 := ⟨n%900, Nat.mod_lt _ (by decide)⟩
      have hv := scan_spec (keep r.val) (valid r.val) 31 0 (cert r) t ht short
      change valid (n%900) t (tally (keep (n%900)) t) = true at hv
      rw [ticks_eq, ticks_mod] at hv
      have heq (c : Nat) : valid (n%900) t c = valid n t c := by
        unfold valid bound periodGain
        rw [show n%900%4=n%4 by omega]
      exact (heq _).symm.trans hv
    · let r : Fin 36 := ⟨n%36, Nat.mod_lt _ (by decide)⟩
      let s : Fin 25 := ⟨n%25, Nat.mod_lt _ (by decide)⟩
      have hco := scan_spec (coarse r.val) (coarseTest r.val) 611 0 (coarse_cert r) t ht hmax
      have hlo := scan_spec (loss s.val) (fun t c => decide (c ≤ allowance t)) 611 0 (loss_cert s) t ht hmax
      have hr : coarse r.val = coarse n := by
        funext a
        change ((n%36%4 != a%4) && (n%36%9 != a%9)) = _
        rw [show n%36%4=n%4 by omega, show n%36%9=n%9 by omega]
        rfl
      have hs : loss s.val = loss n := by
        funext a
        change (n%25%25 == a%25) = _
        rw [Nat.mod_mod]
        rfl
      rw [hr] at hco
      rw [hs, decide_eq_true_eq] at hlo
      change coarseTest (n%36) t (tally (coarse n) t) = true at hco
      have htest (c : Nat) : coarseTest (n%36) t c = coarseTest n t c := by
        unfold coarseTest bound periodGain
        rw [show n%36%4=n%4 by omega]
      rw [htest] at hco
      have hc := count_bound n t
      simp only [coarseTest, valid, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hco ⊢
      constructor
      · right
        have := hco.1.resolve_left (by omega)
        omega
      · rcases hco.2 with h | h
        · exact Or.inl h
        · right
          omega
  have hg := window 600 (by decide) (by decide)
  simp only [valid, Bool.and_eq_true] at hg
  have hgain : periodGain n ≤ ticks n 600 := by simpa using hg.2
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m ≤ 611
    · have hgood := window m (by omega) h
      simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hgood
      exact hgood.1.resolve_left (by omega)
    · let t := m-600
      have hsmall : t < m := by dsimp [t]; omega
      have hbig : 12 ≤ t := by dsimp [t]; omega
      have hr := ih _ hsmall hbig
      have hrec := ticks_period n t
      have he : t+600=m := by dsimp [t]; omega
      rw [he] at hrec
      simp only [bound, periodGain] at hr hgain ⊢
      split at hgain <;> simp_all <;> omega
private theorem pair_fib (k : Nat) :
    pair k = (Nat.fib k % 900, Nat.fib (k+1) % 900) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change nextPair (pair k) = (Nat.fib (k+1) % 900, Nat.fib (k+2) % 900)
    rw [ih]
    apply Prod.ext
    · rfl
    · change (Nat.fib k % 900 + Nat.fib (k+1) % 900) % 900 = Nat.fib (k+2) % 900
      rw [Nat.fib_add_two]
      exact (Nat.add_mod _ _ _).symm

private theorem keep_iff (n k : Nat) : keep n (pair k).1 = true ↔
    Nat.fib k % 4 ≠ n % 4 ∧ Nat.fib k % 9 ≠ n % 9 ∧ Nat.fib k % 25 ≠ n % 25 := by
  rw [pair_fib]
  change keep n (Nat.fib k % 900) = true ↔ _
  simp only [keep, show Nat.fib k % 900 % 4 = Nat.fib k % 4 by omega,
    show Nat.fib k % 900 % 9 = Nat.fib k % 9 by omega,
    show Nat.fib k % 900 % 25 = Nat.fib k % 25 by omega, Bool.and_eq_true, bne_iff_ne]
  grind

private def selected (n t : Nat) := (Finset.Icc 2 (t+1)).filter
  (fun k => keep n (pair k).1 = true)

private theorem selected_card (n t : Nat) : (selected n t).card = ticks n t := by
  induction t with
  | zero => simp [selected, ticks]
  | succ t ih =>
    have hn : t+2 ∉ selected n t := by
      intro h
      have hx := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
      omega
    by_cases hk : keep n (pair (t+2)).1 = true
    · have hs : selected n (t+1) = insert (t+2) (selected n t) := by
        ext k
        simp only [selected, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        grind
      rw [hs, Finset.card_insert_of_notMem hn, ih, ticks, hk] <;> rfl
    · have hs : selected n (t+1) = selected n t := by
        ext k
        simp only [selected, Finset.mem_filter, Finset.mem_Icc]
        grind
      rw [hs, ih, ticks, Bool.eq_false_iff.mpr hk] <;> rfl

end FibWheel304331

open FibWheel304331

theorem OMA.solution : OMA.R_oeis_a304331_R1_H2_R1.H1 := by
  intro n m hm
  let t := m-1
  have ht : 12 ≤ t := by dsimp [t]; omega
  have hem : t+1=m := by dsimp [t]; omega
  have hc := global small_certificate n t ht
  rw [← selected_card] at hc
  unfold selected at hc
  rw [hem] at hc
  change (if n%4=1 then (m-4)/3 else (m-6)/2) <
    (((Finset.Icc 2 m).filter (fun k => Nat.fib k%4 ≠ n%4)).filter
      (fun k => Nat.fib k%9 ≠ n%9 ∧ Nat.fib k%25 ≠ n%25)).card
  have hs : ((Finset.Icc 2 m).filter (fun k => keep n (pair k).1 = true)) =
    (((Finset.Icc 2 m).filter (fun k => Nat.fib k%4 ≠ n%4)).filter
      (fun k => Nat.fib k%9 ≠ n%9 ∧ Nat.fib k%25 ≠ n%25)) := by
    ext k
    simp only [Finset.mem_filter, keep_iff]
    tauto
  rw [← hs]
  simpa only [bound, beq_iff_eq] using hc
