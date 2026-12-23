import OMAReductions.R_oeis_a338024_R1

namespace OMA.A338024H1
open OMA.S_oeis_a338024

/-- Base-4 encoding of a position, the largest disk as the top digit. -/
def enc : {n : ℕ} → (Fin n → Fin 4) → ℕ
  | 0, _ => 0
  | n + 1, s => enc (Fin.init s) + (s (Fin.last n) : ℕ) * 4 ^ n

lemma enc_update : ∀ {n : ℕ} (s : Fin n → Fin 4) (k : Fin n) (v : Fin 4),
    enc (Function.update s k v) + (s k : ℕ) * 4 ^ (k : ℕ) = enc s + (v : ℕ) * 4 ^ (k : ℕ)
  | 0, _, k, _ => k.elim0
  | n + 1, s, k, v => by
    induction k using Fin.lastCases with
    | last =>
      simp only [enc, Fin.init_update_last, Function.update_self, Fin.val_last]
      ring
    | cast k =>
      have ih := enc_update (Fin.init s) k v
      simp only [enc, Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_lt_last k).ne', Fin.val_castSucc]
      simp only [Fin.init] at ih ⊢
      omega

/-- The bitset of all encodings whose `j`-th digit `d` satisfies `A j d`. -/
def prodMask (A : ℕ → Fin 4 → Bool) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    (if A n 0 then prodMask A n else 0) ||| (if A n 1 then prodMask A n <<< 4 ^ n else 0) |||
      (if A n 2 then prodMask A n <<< (2 * 4 ^ n) else 0) |||
      (if A n 3 then prodMask A n <<< (3 * 4 ^ n) else 0)

lemma testBit_shift_add (P x c : ℕ) : (P <<< c).testBit (x + c) = P.testBit x := by
  simp [Nat.testBit_shiftLeft]

lemma testBit_prodMask (A : ℕ → Fin 4 → Bool) : ∀ {n : ℕ} (s : Fin n → Fin 4),
    (∀ j : Fin n, A j (s j) = true) → (prodMask A n).testBit (enc s) = true
  | 0, _, _ => by simp [prodMask, enc]
  | n + 1, s, h => by
    have ih := testBit_prodMask A (Fin.init s) (fun j => h j.castSucc)
    have hl := h (Fin.last n)
    simp only [Fin.val_last] at hl
    simp only [prodMask, enc, Nat.testBit_or]
    generalize s (Fin.last n) = d at hl
    fin_cases d <;> simp_all

def legalA (k : ℕ) (p : Fin 4) (j : ℕ) (d : Fin 4) : Bool :=
  if j < k then d ≠ p && d ≠ p + 1 else if j = k then d = p else true

def shift (k : ℕ) (p : Fin 4) (X : ℕ) : ℕ :=
  if p = 3 then X >>> (3 * 4 ^ k) else X <<< 4 ^ k

def moveSet (n k : ℕ) (S : ℕ) : ℕ :=
  shift k 0 (S &&& prodMask (legalA k 0) n) ||| shift k 1 (S &&& prodMask (legalA k 1) n) |||
    shift k 2 (S &&& prodMask (legalA k 2) n) ||| shift k 3 (S &&& prodMask (legalA k 3) n)

/-- Over-approximation of the positions one move after those in `S`. -/
def nextSet (n S : ℕ) : ℕ := (List.range n).foldl (fun acc k => acc ||| moveSet n k S) 0

lemma testBit_foldl_or (g : ℕ → ℕ) (y : ℕ) : ∀ (l : List ℕ) (acc k : ℕ), k ∈ l →
    (g k).testBit y = true → (l.foldl (fun a k => a ||| g k) acc).testBit y = true := by
  have keep : ∀ (l : List ℕ) (acc : ℕ), acc.testBit y = true →
      (l.foldl (fun a k => a ||| g k) acc).testBit y = true := by
    intro l
    induction l with
    | nil => intro acc h; simpa using h
    | cons x l ih => intro acc h; exact ih _ (by simp [Nat.testBit_or, h])
  intro l
  induction l with
  | nil => intro _ _ h; simp at h
  | cons x l ih =>
    intro acc k hk hg
    rcases List.mem_cons.mp hk with rfl | hk
    · exact keep l _ (by simp [Nat.testBit_or, hg])
    · exact ih _ k hk hg

lemma step_mem {n : ℕ} (S : ℕ) (s t : Fin n → Fin 4) (hs : S.testBit (enc s) = true)
    (h : Step s t) : (nextSet n S).testBit (enc t) = true := by
  obtain ⟨k, hk, rfl⟩ := h
  have hm : (S &&& prodMask (legalA k (s k)) n).testBit (enc s) = true := by
    rw [Nat.testBit_and, hs, testBit_prodMask]
    · rfl
    intro j
    simp only [legalA]
    rcases lt_trichotomy j k with hj | rfl | hj
    · have := hk j hj
      simp [hj, this.1, this.2]
    · simp
    · simp [show ¬ (j : ℕ) < k from fun h => absurd hj (not_lt.mpr (le_of_lt h)),
        show (j : ℕ) ≠ k from fun h => (ne_of_gt hj) (Fin.ext h)]
  have he := enc_update s k (s k + 1)
  apply testBit_foldl_or _ _ (List.range n) 0 k (List.mem_range.mpr k.2)
  have hsh : (shift k (s k) (S &&& prodMask (legalA k (s k)) n)).testBit
      (enc (Function.update s k (s k + 1))) = true := by
    unfold shift
    by_cases h3 : s k = 3
    · rw [if_pos h3, Nat.testBit_shiftRight]
      have h0 : s k + 1 = 0 := by rw [h3]; decide
      rw [h0, h3] at he
      rw [h0]
      rw [h3] at hm ⊢
      have he' : 3 * 4 ^ (k : ℕ) + enc (Function.update s k 0) = enc s := by
        simp only [Fin.val_zero, zero_mul, add_zero] at he
        have : ((3 : Fin 4) : ℕ) = 3 := rfl
        omega
      rw [he']
      exact hm
    · rw [if_neg h3]
      have hv : ((s k + 1 : Fin 4) : ℕ) = (s k : ℕ) + 1 := by
        rw [Fin.val_add_one_of_lt]
        exact lt_of_le_of_ne (Fin.le_last _) h3
      rw [hv] at he
      rw [show enc (Function.update s k (s k + 1)) = enc s + 4 ^ (k : ℕ) by
        rw [add_mul, one_mul] at he; omega, testBit_shift_add]
      exact hm
  unfold moveSet
  generalize hp : s k = p at hsh
  fin_cases p <;> simp_all [Nat.testBit_or]


/-- `true` when bit `c` is clear in the first `m` layers, starting from `S`. -/
def allClear (n c : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | S, m + 1 => !S.testBit c && allClear n c (nextSet n S) m

lemma allClear_spec (n c : ℕ) : ∀ (m S : ℕ), allClear n c S m = true →
    ∀ i < m, ((nextSet n)^[i] S).testBit c = false
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, S, h, i, hi => by
    simp only [allClear, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact allClear_spec n c m _ h.2 i (by omega)

lemma path_mem {n m : ℕ} (f : Fin (m + 1) → (Fin n → Fin 4))
    (h0 : f 0 = fun _ => 0) (hs : ∀ i : Fin m, Step (f i.castSucc) (f i.succ)) :
    ∀ i : ℕ, (hi : i < m + 1) → ((nextSet n)^[i] 1).testBit (enc (f ⟨i, hi⟩)) = true := by
  intro i
  induction i with
  | zero =>
    intro hi
    have : enc (f ⟨0, hi⟩) = 0 := by
      rw [show (⟨0, hi⟩ : Fin (m + 1)) = 0 from rfl, h0]
      clear h0 hs f
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [enc]
        rw [show (Fin.init fun _ : Fin (n + 1) => (0 : Fin 4)) = fun _ => 0 from rfl, ih]
        simp
    rw [this, Function.iterate_zero_apply]
    decide
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply']
    exact step_mem _ _ _ (ih (by omega)) (hs ⟨i, by omega⟩)

lemma lower (n v : ℕ) (h : allClear n (enc (fun _ : Fin n => (1 : Fin 4))) 1 v = true) (m : ℕ)
    (hm : Solvable n m) : v ≤ m := by
  obtain ⟨f, h0, hl, hs⟩ := hm
  by_contra hlt
  have h1 := path_mem f h0 hs m (by omega)
  rw [show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, hl] at h1
  have h2 := allClear_spec n _ v 1 h m (by omega)
  rw [h1] at h2
  exact Bool.noConfusion h2

instance {n : ℕ} (s : Fin n → Fin 4) (k : Fin n) : Decidable (Legal s k) := by
  unfold Legal; infer_instance

/-- Play the moves (disk indices) from `s`; `true` when each is legal and the end is `t`. -/
def run {n : ℕ} (s t : Fin n → Fin 4) : List (Fin n) → Bool
  | [] => decide (s = t)
  | k :: ks => decide (Legal s k) && run (Function.update s k (s k + 1)) t ks

lemma run_spec {n : ℕ} (t : Fin n → Fin 4) : ∀ (ks : List (Fin n)) (s : Fin n → Fin 4),
    run s t ks = true → ∃ f : Fin (ks.length + 1) → (Fin n → Fin 4), f 0 = s ∧
      f (Fin.last _) = t ∧ ∀ i : Fin ks.length, Step (f i.castSucc) (f i.succ)
  | [], s, h => ⟨fun _ => s, rfl, by simpa [run] using h, fun i => i.elim0⟩
  | k :: ks, s, h => by
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨f, f0, fl, fs⟩ := run_spec t ks _ h.2
    refine ⟨Fin.cons s f, by simp, by simpa [← Fin.succ_last] using fl, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hst : Step s (Function.update s k (s k + 1)) := ⟨k, h.1, rfl⟩
      simpa [f0] using hst
    · simpa [← Fin.succ_castSucc] using fs j

lemma a_eq (n v : ℕ) (ks : List (Fin n)) (hlen : ks.length = v)
    (hrun : run (fun _ => 0) (fun _ => 1) ks = true)
    (hclear : allClear n (enc (fun _ : Fin n => (1 : Fin 4))) 1 v = true) : a n = v := by
  have hsol : Solvable n v := hlen ▸ run_spec _ ks _ hrun
  apply le_antisymm (Nat.sInf_le hsol)
  exact le_csInf ⟨v, hsol⟩ (fun m hm => lower n v hclear m hm)

end OMA.A338024H1


-- Step oeis-a338024.R1.H1: hypothesis H1 of reduction oeis-a338024.R1
-- Credit: @shtorin
-- H1 := ∀ n < 8, (OMA.S_oeis_a338024.a n : ℤ) = ([0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519] : List ℤ).getD n 0

theorem OMA.solution : OMA.R_oeis_a338024_R1.H1 := by
  intro n hn
  interval_cases n
  · rw [OMA.A338024H1.a_eq 0 0 [] rfl (by decide +kernel) (by decide +kernel)]
    rfl
  · rw [OMA.A338024H1.a_eq 1 1 [0] rfl (by decide +kernel) (by decide +kernel)]
    rfl
  · rw [OMA.A338024H1.a_eq 2 6 [0, 0, 0, 1, 0, 0] rfl (by decide +kernel) (by decide +kernel)]
    rfl
  · rw [OMA.A338024H1.a_eq 3 15 [0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 0] rfl (by decide +kernel) (by decide +kernel)]
    rfl
  · rw [OMA.A338024H1.a_eq 4 28 [0, 0, 0, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 1, 0, 0] rfl (by decide +kernel) (by decide +kernel)]
    rfl
  · rw [OMA.A338024H1.a_eq 5 57 [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 0, 0, 2, 3, 0, 0, 1, 2, 0, 1, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 2, 0, 0, 1, 3, 0, 0, 2, 1, 0, 2, 1, 0, 1, 0, 0] rfl (by decide +kernel) (by decide +kernel)]
    rfl
  · rw [OMA.A338024H1.a_eq 6 98 [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 0, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 1, 0, 0] rfl (by decide +kernel) (by decide +kernel)]
    rfl
  · rw [OMA.A338024H1.a_eq 7 179 [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 0, 0, 3, 2, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 1, 0, 0] rfl (by decide +kernel) (by decide +kernel)]
    rfl
