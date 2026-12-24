import OMAReductions.R_wpc_omv_conjecture_R2

-- Proof of wpc-omv-conjecture.R2.H1
-- Credit: @bigdegenenergy

/-!
# Unconditional Quadratic Lower Bound for Online Boolean Matrix–Vector Multiplication

We prove `OMA.R_wpc_omv_conjecture_R2.H1`: every randomized `OnlineWordRAM` algorithm solving OMv
with probability at least `2 / 3` on `n × n` inputs uses at least `n ^ 2` total steps.

The argument tracks the Hamming distance on `Fin n` of the output buffer `outBuf`:
- Each `step` modifies at most one entry of `outBuf` (via `writeOut`).
- By induction on `runPhase`, a phase consuming `budget - rem` steps changes at most `budget - rem`
  entries of `outBuf` on `Fin n`.
- On the identity matrix `M = I` and alternating constant vectors `v_r = (r % 2 == 0)`, round `r`
  must end with `outBuf` equal to `decide (r % 2 = 0)` on `Fin n`. Combining preprocessing with all
  `n` rounds via the Hamming triangle inequality forces `n ^ 2 ≤ T n` for every accepting random
  string, and success probability `≥ 2 / 3` guarantees at least one accepting random string.
-/

open OMA.S_wpc_omv_conjecture

namespace WpcOmvR2H1

/-- Hamming distance between two output buffers restricted to `Fin n`. -/
def hamming (n : ℕ) (f g : ℕ → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => f i.val ≠ g i.val).card

lemma hamming_self (n : ℕ) (f : ℕ → Bool) : hamming n f f = 0 := by
  simp [hamming]

lemma hamming_triangle (n : ℕ) (f g h : ℕ → Bool) :
    hamming n f h ≤ hamming n f g + hamming n g h := by
  unfold hamming
  have hsub :
      (Finset.univ.filter fun i : Fin n => f i.val ≠ h i.val) ⊆
      (Finset.univ.filter fun i : Fin n => f i.val ≠ g i.val) ∪
      (Finset.univ.filter fun i : Fin n => g i.val ≠ h i.val) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hfg : f i.val = g i.val
    · right
      rwa [← hfg]
    · left
      exact hfg
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

lemma hamming_update_le_one (n : ℕ) (f : ℕ → Bool) (a : ℕ) (b : Bool) :
    hamming n f (Function.update f a b) ≤ 1 := by
  unfold hamming
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hia : i.val = a := by
    by_contra hne
    exact hi (by simp [Function.update_of_ne hne])
  have hja : j.val = a := by
    by_contra hne
    exact hj (by simp [Function.update_of_ne hne])
  exact Fin.ext (hia.trans hja.symm)

lemma step_hamming (alg : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vOpt : Option (Fin n → Bool)) (rand : ℕ → Bool) (st : State alg.numRegs) :
    hamming n st.outBuf (step alg w n M vOpt rand st).outBuf ≤ 1 := by
  by_cases hhalt : st.halted = true
  · simp [step, hhalt, hamming_self]
  · by_cases hpc : st.pc < alg.progLen
    · simp only [step, hhalt, ↓reduceIte, hpc, ↓reduceDIte]
      cases alg.prog ⟨st.pc, hpc⟩ with
      | writeOut idx val =>
        simpa using hamming_update_le_one n st.outBuf (st.reg idx) (decide (st.reg val ≠ 0))
      | _ =>
        simp [hamming_self]
    · simp [step, hhalt, hpc, hamming_self]

lemma runPhase_hamming (alg : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vOpt : Option (Fin n → Bool)) (rand : ℕ → Bool) :
    ∀ (budget : ℕ) (st : State alg.numRegs),
      (runPhase alg w n M vOpt rand budget st).2 ≤ budget ∧
      hamming n st.outBuf (runPhase alg w n M vOpt rand budget st).1.outBuf ≤
        budget - (runPhase alg w n M vOpt rand budget st).2
  | 0, st => by
    simp [runPhase, hamming_self]
  | budget + 1, st => by
    simp only [runPhase]
    split_ifs with hhalt
    · simp [hamming_self]
    · obtain ⟨hrem, hham⟩ :=
        runPhase_hamming alg w n M vOpt rand budget (step alg w n M vOpt rand st)
      have hstep := step_hamming alg w n M vOpt rand st
      have htri := hamming_triangle n st.outBuf (step alg w n M vOpt rand st).outBuf
        (runPhase alg w n M vOpt rand budget (step alg w n M vOpt rand st)).1.outBuf
      omega

/-- The `n × n` Boolean identity matrix. -/
def idMat (n : ℕ) : Matrix (Fin n) (Fin n) Bool :=
  fun i j => decide (i = j)

lemma boolMatVec_idMat {n : ℕ} (v : Fin n → Bool) :
    boolMatVec (idMat n) v = v := by
  funext i
  simp [boolMatVec, idMat]

/-- Alternating constant query vectors: all `true` on even rounds, all `false` on odd rounds. -/
def altVecs (n : ℕ) : Fin n → Fin n → Bool :=
  fun r _ => decide (r.val % 2 = 0)

lemma hamming_const_eq_zero {n : ℕ} (b : Bool) (g : ℕ → Bool)
    (h : ∀ i : Fin n, g i.val = b) :
    hamming n (fun _ => b) g = 0 := by
  unfold hamming
  have hempty : (Finset.univ.filter fun i : Fin n => b ≠ g i.val) = ∅ := by
    ext i
    simp [h i]
  simp [hempty]

lemma hamming_const_ne_eq {n : ℕ} (b c : Bool) (hbc : b ≠ c) (g : ℕ → Bool)
    (h : ∀ i : Fin n, g i.val = c) :
    hamming n (fun _ => b) g = n := by
  unfold hamming
  have hall : (Finset.univ.filter fun i : Fin n => b ≠ g i.val) = Finset.univ := by
    ext i
    simp [h i, hbc]
  simp [hall]

lemma runRounds_budget_bound (alg : OnlineWordRAM) (w n : ℕ) (rand : ℕ → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (st : State alg.numRegs) (budget : ℕ),
      runRounds alg w n (idMat n) (altVecs n) rand k hk st budget = true →
      k * n ≤ budget + hamming n (fun _ => decide ((n - k) % 2 = 1)) st.outBuf
  | 0, _, _, _, _ => by
    simp
  | k + 1, hk, st, budget, hrun => by
    dsimp only [runRounds] at hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrun
    rcases hrun with ⟨⟨_, hOut⟩, hNext⟩
    let r : Fin n := ⟨n - (k + 1), by omega⟩
    let stStart : State alg.numRegs := { st with pc := alg.roundEntry, halted := false }
    set res := runPhase alg w n (idMat n) (some (altVecs n r)) rand budget stStart
    have hOutVal : ∀ i : Fin n, res.1.outBuf i.val = decide ((n - (k + 1)) % 2 = 0) := by
      intro i
      have hi := congr_fun hOut i
      rw [boolMatVec_idMat] at hi
      exact hi
    have hne : decide ((n - (k + 1)) % 2 = 1) ≠ decide ((n - (k + 1)) % 2 = 0) := by
      intro h
      simp only [decide_eq_decide] at h
      omega
    have hham_full :
        hamming n (fun _ => decide ((n - (k + 1)) % 2 = 1)) res.1.outBuf = n :=
      hamming_const_ne_eq _ _ hne _ hOutVal
    have hmod : decide ((n - k) % 2 = 1) = decide ((n - (k + 1)) % 2 = 0) := by
      simp only [decide_eq_decide]
      omega
    have hham_zero :
        hamming n (fun _ => decide ((n - k) % 2 = 1)) res.1.outBuf = 0 :=
      hamming_const_eq_zero _ _ (fun i => by rw [hOutVal i, hmod])
    have hIH := runRounds_budget_bound alg w n rand k (by omega) res.1 res.2 hNext
    rw [hham_zero, add_zero] at hIH
    obtain ⟨hrem, hphase⟩ :=
      runPhase_hamming alg w n (idMat n) (some (altVecs n r)) rand budget stStart
    change res.2 ≤ budget at hrem
    change hamming n st.outBuf res.1.outBuf ≤ budget - res.2 at hphase
    have htri :=
      hamming_triangle n (fun _ => decide ((n - (k + 1)) % 2 = 1)) st.outBuf res.1.outBuf
    rw [hham_full] at htri
    have hsucc : (k + 1) * n = k * n + n := by ring
    omega

lemma succeeds_budget_ge_sq (alg : OnlineWordRAM) {n budget : ℕ}
    (r : Fin budget → Bool)
    (hsuc : OMA.S_wpc_omv_conjecture.succeeds alg (idMat n) (altVecs n) budget r = true) :
    n ^ 2 ≤ budget := by
  unfold OMA.S_wpc_omv_conjecture.succeeds at hsuc
  dsimp only at hsuc
  set w := alg.wordMult * (Nat.log2 n + 1)
  set rand : ℕ → Bool := fun k => if hk : k < budget then r ⟨k, hk⟩ else false
  set prep := runPhase alg w n (idMat n) none rand budget (initState alg w n)
  have hrounds : runRounds alg w n (idMat n) (altVecs n) rand n le_rfl prep.1 prep.2 = true := by
    simp only [Bool.and_eq_true] at hsuc
    exact hsuc.2
  have hrb := runRounds_budget_bound alg w n rand n le_rfl prep.1 prep.2 hrounds
  obtain ⟨hrem, hphase⟩ :=
    runPhase_hamming alg w n (idMat n) none rand budget (initState alg w n)
  change prep.2 ≤ budget at hrem
  change hamming n (fun _ => false) prep.1.outBuf ≤ budget - prep.2 at hphase
  have hzero : (fun _ : ℕ => decide ((n - n) % 2 = 1)) = (fun _ : ℕ => false) := by
    funext _
    simp
  rw [hzero] at hrb
  have hsq : n ^ 2 = n * n := sq n
  omega

end WpcOmvR2H1

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R2.H1 := by
  intro alg T hSolves n hn
  have hprob := hSolves n hn (WpcOmvR2H1.idMat n) (WpcOmvR2H1.altVecs n)
  have hpos_pow : 0 < 2 ^ (T n) := Nat.pos_of_ne_zero (by positivity)
  have hcard_pos :
      0 < (Finset.univ.filter fun r : Fin (T n) → Bool =>
        OMA.S_wpc_omv_conjecture.succeeds alg (WpcOmvR2H1.idMat n) (WpcOmvR2H1.altVecs n) (T n) r =
          true).card := by
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  exact WpcOmvR2H1.succeeds_budget_ge_sq alg r hr
