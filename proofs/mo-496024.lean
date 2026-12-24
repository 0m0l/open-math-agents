import OMAStatements.S_mo_496024
import Mathlib.Logic.Basic

namespace OMA.S_mo_496024

/-!
## Part 0: Core `Fin p` arithmetic, `fpSum`, `natSum`, `pairIdx`/`monIdx`, and `natBinom` lemmas
-/

private theorem fpZero_val {p : Nat} (hp : 0 < p) : (fpZero hp).val = 0 := rfl
private theorem fpOne_val {p : Nat} (hp : 1 < p) : (fpOne hp).val = 1 := rfl
private theorem fpOfNat_val {p : Nat} (hp : 0 < p) (n : Nat) : (fpOfNat hp n).val = n % p := rfl
private theorem fpAdd_val {p : Nat} (a b : Fin p) : (fpAdd a b).val = (a.val + b.val) % p := rfl
private theorem fpNeg_val {p : Nat} (a : Fin p) : (fpNeg a).val = (p - a.val) % p := rfl
private theorem fpMul_val {p : Nat} (a b : Fin p) : (fpMul a b).val = (a.val * b.val) % p := rfl

private theorem fpAdd_comm {p : Nat} (a b : Fin p) : fpAdd a b = fpAdd b a := by
  apply Fin.ext; simp only [fpAdd_val, Nat.add_comm]

private theorem fpAdd_assoc {p : Nat} (a b c : Fin p) :
    fpAdd (fpAdd a b) c = fpAdd a (fpAdd b c) := by
  apply Fin.ext; simp only [fpAdd_val, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem fpAdd_zero {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd a (fpZero hp) = a := by
  apply Fin.ext; simp only [fpAdd_val, fpZero_val, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

private theorem fpZero_add {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd (fpZero hp) a = a := by
  rw [fpAdd_comm, fpAdd_zero]

private theorem fpAdd_neg {p : Nat} (hp : 0 < p) (a : Fin p) :
    fpAdd a (fpNeg a) = fpZero hp := by
  apply Fin.ext
  simp only [fpAdd_val, fpNeg_val, fpZero_val, Nat.add_mod_mod]
  rw [Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self]

private theorem fpNeg_add {p : Nat} (hp : 0 < p) (a : Fin p) :
    fpAdd (fpNeg a) a = fpZero hp := by
  rw [fpAdd_comm, fpAdd_neg hp]

private theorem fpNeg_zero {p : Nat} (hp : 0 < p) : fpNeg (fpZero hp) = fpZero hp := by
  apply Fin.ext; simp only [fpNeg_val, fpZero_val, Nat.sub_zero, Nat.mod_self]

private theorem fpSub_self {p : Nat} (hp : 0 < p) (a : Fin p) :
    fpSub a a = fpZero hp := fpAdd_neg hp a

private theorem fpSub_zero {p : Nat} (hp : 0 < p) (a : Fin p) :
    fpSub a (fpZero hp) = a := by
  unfold fpSub; rw [fpNeg_zero, fpAdd_zero]

private theorem fpZero_sub {p : Nat} (hp : 0 < p) (a : Fin p) :
    fpSub (fpZero hp) a = fpNeg a := by
  unfold fpSub; rw [fpZero_add]

private theorem fpSub_eq_zero_iff {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpSub a b = fpZero hp ↔ a = b := by
  constructor
  · intro h
    have h1 : fpAdd (fpSub a b) b = fpAdd (fpZero hp) b := congrArg (fun x => fpAdd x b) h
    unfold fpSub at h1
    rw [fpAdd_assoc, fpNeg_add hp, fpAdd_zero, fpZero_add] at h1
    exact h1
  · intro h; subst h; exact fpSub_self hp a

private theorem fpNeg_add_dist {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpNeg (fpAdd a b) = fpAdd (fpNeg a) (fpNeg b) := by
  have h : fpAdd (fpAdd a b) (fpAdd (fpNeg a) (fpNeg b)) = fpZero hp := by
    calc fpAdd (fpAdd a b) (fpAdd (fpNeg a) (fpNeg b))
        = fpAdd (fpAdd a (fpNeg a)) (fpAdd b (fpNeg b)) := by
            rw [fpAdd_assoc, ← fpAdd_assoc b (fpNeg a) (fpNeg b), fpAdd_comm b (fpNeg a),
                fpAdd_assoc (fpNeg a) b (fpNeg b), ← fpAdd_assoc]
      _ = fpAdd (fpZero hp) (fpZero hp) := by rw [fpAdd_neg hp, fpAdd_neg hp]
      _ = fpZero hp := fpAdd_zero hp _
  have h2 := congrArg (fpAdd (fpNeg (fpAdd a b))) h
  rw [← fpAdd_assoc, fpNeg_add hp, fpZero_add, fpAdd_zero] at h2
  exact h2.symm

private theorem fpMul_comm {p : Nat} (a b : Fin p) : fpMul a b = fpMul b a := by
  apply Fin.ext; simp only [fpMul_val, Nat.mul_comm]

private theorem fpMul_assoc {p : Nat} (a b c : Fin p) :
    fpMul (fpMul a b) c = fpMul a (fpMul b c) := by
  apply Fin.ext; simp only [fpMul_val, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private theorem fpMul_zero {p : Nat} (hp : 0 < p) (a : Fin p) :
    fpMul a (fpZero hp) = fpZero hp := by
  apply Fin.ext; simp only [fpMul_val, fpZero_val, Nat.mul_zero, Nat.zero_mod]

private theorem fpZero_mul {p : Nat} (hp : 0 < p) (a : Fin p) :
    fpMul (fpZero hp) a = fpZero hp := by
  rw [fpMul_comm, fpMul_zero]

private theorem fpMul_one {p : Nat} (hp : 1 < p) (a : Fin p) :
    fpMul a (fpOne hp) = a := by
  apply Fin.ext; simp only [fpMul_val, fpOne_val, Nat.mul_one, Nat.mod_eq_of_lt a.isLt]

private theorem fpOne_mul {p : Nat} (hp : 1 < p) (a : Fin p) :
    fpMul (fpOne hp) a = a := by
  rw [fpMul_comm, fpMul_one]

private theorem fpMul_add {p : Nat} (a b c : Fin p) :
    fpMul a (fpAdd b c) = fpAdd (fpMul a b) (fpMul a c) := by
  apply Fin.ext
  simp only [fpMul_val, fpAdd_val, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

private theorem fpAdd_mul {p : Nat} (a b c : Fin p) :
    fpMul (fpAdd a b) c = fpAdd (fpMul a c) (fpMul b c) := by
  rw [fpMul_comm, fpMul_add, fpMul_comm c a, fpMul_comm c b]

private theorem fpMul_neg {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpMul a (fpNeg b) = fpNeg (fpMul a b) := by
  have h : fpAdd (fpMul a b) (fpMul a (fpNeg b)) = fpZero hp := by
    rw [← fpMul_add, fpAdd_neg hp, fpMul_zero]
  have h2 := congrArg (fpAdd (fpNeg (fpMul a b))) h
  rw [← fpAdd_assoc, fpNeg_add hp, fpZero_add, fpAdd_zero] at h2
  exact h2

private theorem fpNeg_mul {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpMul (fpNeg a) b = fpNeg (fpMul a b) := by
  rw [fpMul_comm, fpMul_neg hp, fpMul_comm]

private theorem fpMul_sub {p : Nat} (hp : 0 < p) (a b c : Fin p) :
    fpMul a (fpSub b c) = fpSub (fpMul a b) (fpMul a c) := by
  unfold fpSub; rw [fpMul_add, fpMul_neg hp]

private theorem fpSub_mul {p : Nat} (hp : 0 < p) (a b c : Fin p) :
    fpMul (fpSub a b) c = fpSub (fpMul a c) (fpMul b c) := by
  unfold fpSub; rw [fpAdd_mul, fpNeg_mul hp]

private theorem fpOfNat_zero {p : Nat} (hp : 0 < p) : fpOfNat hp 0 = fpZero hp := by
  apply Fin.ext; simp only [fpOfNat_val, fpZero_val, Nat.zero_mod]

private theorem fpOfNat_one {p : Nat} (hp : 1 < p) :
    fpOfNat (Nat.lt_trans Nat.zero_lt_one hp) 1 = fpOne hp := by
  apply Fin.ext; simp only [fpOfNat_val, fpOne_val, Nat.mod_eq_of_lt hp]

private theorem fpOfNat_add {p : Nat} (hp : 0 < p) (a b : Nat) :
    fpOfNat hp (a + b) = fpAdd (fpOfNat hp a) (fpOfNat hp b) := by
  apply Fin.ext; simp only [fpOfNat_val, fpAdd_val, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem fpOfNat_mul {p : Nat} (hp : 0 < p) (a b : Nat) :
    fpOfNat hp (a * b) = fpMul (fpOfNat hp a) (fpOfNat hp b) := by
  apply Fin.ext; simp only [fpOfNat_val, fpMul_val, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem fpOfNat_eq_zero_of_dvd {p : Nat} (hp : 0 < p) {n : Nat} (h : p ∣ n) :
    fpOfNat hp n = fpZero hp := by
  apply Fin.ext; simp only [fpOfNat_val, fpZero_val, Nat.dvd_iff_mod_eq_zero.mp h]

/-! `natSum` and `fpSum` lemmas -/

private def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

private theorem natSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem natSum_zero (n : Nat) : natSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natSum, ih, Nat.add_zero]

private theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natSum, ih]; omega

private theorem natSum_mul_left (n : Nat) (c : Nat) (f : Nat → Nat) :
    natSum n (fun i => c * f i) = c * natSum n f := by
  induction n with
  | zero => simp [natSum]
  | succ m ih => simp only [natSum, ih, Nat.mul_add]

private theorem natSum_split (a b : Nat) (f : Nat → Nat) :
    natSum (a + b) f = natSum a f + natSum b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [natSum]
  | succ k ih =>
    show natSum (a + k + 1) f = natSum a f + (natSum k (fun j => f (a + j)) + f (a + k))
    simp only [natSum, ih, Nat.add_assoc]

private theorem natSum_succ_first (n : Nat) (f : Nat → Nat) :
    natSum (n + 1) f = f 0 + natSum n (fun i => f (i + 1)) := by
  have h := natSum_split 1 n f
  rw [Nat.add_comm 1 n] at h
  simp only [natSum, Nat.zero_add] at h
  simp only [natSum]; rw [h]
  congr 1
  exact natSum_congr (fun i _ => by rw [Nat.add_comm])

private theorem natSum_single {n j : Nat} (hj : j < n) (f : Nat → Nat)
    (h : ∀ i, i < n → i ≠ j → f i = 0) : natSum n f = f j := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [natSum]
    by_cases hjm : j = m
    · subst hjm
      have h1 : natSum j f = 0 := by
        rw [natSum_congr (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), natSum_zero]
      rw [h1, Nat.zero_add]
    · have hj' : j < m := by omega
      rw [ih hj' (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne),
          h m (Nat.lt_succ_self m) (Ne.symm hjm), Nat.add_zero]

private theorem natSum_pair (m n : Nat) (f : Nat → Nat) :
    natSum (m * n) f = natSum m (fun i => natSum n (fun j => f (i * n + j))) := by
  induction m with
  | zero => simp [natSum]
  | succ k ih =>
    have hmul : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul, natSum_split, ih]
    rfl

private theorem natSum_mod_congr {p n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i % p = g i % p) : natSum n f % p = natSum n g % p := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [Nat.add_mod, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m), ← Nat.add_mod]

private theorem natSum_dvd {p n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → p ∣ f i) :
    p ∣ natSum n f := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ m ih =>
    simp only [natSum]
    exact Nat.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

private theorem fpSum_eq_fpOfNat_natSum {p n : Nat} (hp : 0 < p) (f : Fin n → Fin p) :
    fpSum hp f = fpOfNat hp (natSum n (fun i => if h : i < n then (f ⟨i, h⟩).val else 0)) := by
  induction n with
  | zero => simp only [fpSum, natSum, fpOfNat_zero]
  | succ m ih =>
    simp only [fpSum]
    rw [natSum_succ_first, fpOfNat_add]
    congr 1
    · rw [dif_pos (Nat.zero_lt_succ m)]
      apply Fin.ext; simp only [fpOfNat_val, Nat.mod_eq_of_lt (f ⟨0, Nat.zero_lt_succ m⟩).isLt]
    · rw [ih (fun i => f i.succ)]
      congr 1
      apply natSum_congr
      intro i hi
      rw [dif_pos hi, dif_pos (Nat.succ_lt_succ hi)]
      rfl

private theorem fpSum_congr {p n : Nat} (hp : 0 < p) {f g : Fin n → Fin p}
    (h : ∀ i, f i = g i) : fpSum hp f = fpSum hp g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [fpSum]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => h i.succ)]

private theorem fpSum_zero {p n : Nat} (hp : 0 < p) :
    fpSum hp (fun _ : Fin n => fpZero hp) = fpZero hp := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [fpSum, ih, fpAdd_zero]

private theorem fpSum_add {p n : Nat} (hp : 0 < p) (f g : Fin n → Fin p) :
    fpSum hp (fun i => fpAdd (f i) (g i)) = fpAdd (fpSum hp f) (fpSum hp g) := by
  induction n with
  | zero => simp only [fpSum, fpAdd_zero]
  | succ m ih =>
    simp only [fpSum, ih]
    rw [fpAdd_assoc, ← fpAdd_assoc (g ⟨0, _⟩), fpAdd_comm (g ⟨0, _⟩),
        fpAdd_assoc (fpSum hp (fun i => f i.succ)), ← fpAdd_assoc]

private theorem fpSum_neg {p n : Nat} (hp : 0 < p) (f : Fin n → Fin p) :
    fpSum hp (fun i => fpNeg (f i)) = fpNeg (fpSum hp f) := by
  induction n with
  | zero => simp only [fpSum, fpNeg_zero]
  | succ m ih => simp only [fpSum, ih, fpNeg_add_dist hp]

private theorem fpSum_sub {p n : Nat} (hp : 0 < p) (f g : Fin n → Fin p) :
    fpSum hp (fun i => fpSub (f i) (g i)) = fpSub (fpSum hp f) (fpSum hp g) := by
  unfold fpSub; rw [fpSum_add, fpSum_neg]

private theorem fpSum_mul_left {p n : Nat} (hp : 0 < p) (c : Fin p) (f : Fin n → Fin p) :
    fpSum hp (fun i => fpMul c (f i)) = fpMul c (fpSum hp f) := by
  induction n with
  | zero => simp only [fpSum, fpMul_zero]
  | succ m ih => simp only [fpSum, ih, fpMul_add]

private theorem fpSum_mul_right {p n : Nat} (hp : 0 < p) (f : Fin n → Fin p) (c : Fin p) :
    fpSum hp (fun i => fpMul (f i) c) = fpMul (fpSum hp f) c := by
  induction n with
  | zero => simp only [fpSum, fpZero_mul]
  | succ m ih => simp only [fpSum, ih, fpAdd_mul]

private theorem fpSum_swap {p m n : Nat} (hp : 0 < p) (f : Fin m → Fin n → Fin p) :
    fpSum hp (fun i => fpSum hp (fun j => f i j)) =
    fpSum hp (fun j => fpSum hp (fun i => f i j)) := by
  induction m with
  | zero => simp only [fpSum, fpSum_zero]
  | succ k ih =>
    simp only [fpSum, ih]
    rw [← fpSum_add]

private theorem fpSum_single {p n : Nat} (hp : 0 < p) (j : Fin n) (f : Fin n → Fin p)
    (h : ∀ i, i ≠ j → f i = fpZero hp) : fpSum hp f = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [fpSum]
    cases j using Fin.cases with
    | zero =>
      have hrest : fpSum hp (fun i : Fin m => f i.succ) = fpZero hp := by
        rw [fpSum_congr hp (fun i => h i.succ (Fin.succ_ne_zero i)), fpSum_zero]
      rw [hrest, fpAdd_zero]
      rfl
    | succ j' =>
      have h0 : f ⟨0, Nat.zero_lt_succ m⟩ = fpZero hp :=
        h ⟨0, Nat.zero_lt_succ m⟩ (Ne.symm (Fin.succ_ne_zero j'))
      rw [h0, fpZero_add]
      exact ih j' (fun i => f i.succ) (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

private theorem fpSum_pair {p m n : Nat} (hp : 0 < p) (f : Fin (m * n) → Fin p) :
    fpSum hp f = fpSum hp (fun i : Fin m => fpSum hp (fun j : Fin n => f (pairIdx i j))) := by
  rw [fpSum_eq_fpOfNat_natSum hp f, natSum_pair]
  have hinner : ∀ i : Fin m,
      fpSum hp (fun j : Fin n => f (pairIdx i j)) =
      fpOfNat hp (natSum n (fun j => if h : i.val * n + j < m * n then (f ⟨i.val * n + j, h⟩).val else 0)) := by
    intro i
    rw [fpSum_eq_fpOfNat_natSum hp]
    congr 1
    apply natSum_congr
    intro j hj
    have hlt : i.val * n + j < m * n := (pairIdx i ⟨j, hj⟩).isLt
    rw [dif_pos hj, dif_pos hlt]
    rfl
  rw [fpSum_congr hp hinner, fpSum_eq_fpOfNat_natSum hp]
  apply Fin.ext
  simp only [fpOfNat_val]
  apply natSum_mod_congr
  intro i hi
  rw [dif_pos hi, Nat.mod_mod]

/-! `pairIdx` and `monIdx` round-trip lemmas -/

private theorem pairFst_pairIdx {m n : Nat} (a : Fin m) (b : Fin n) :
    pairFst (pairIdx a b) = a := by
  apply Fin.ext
  show (a.val * n + b.val) / n = a.val
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, Nat.add_zero]

private theorem pairSnd_pairIdx {m n : Nat} (hn : 0 < n) (a : Fin m) (b : Fin n) :
    pairSnd hn (pairIdx a b) = b := by
  apply Fin.ext
  show (a.val * n + b.val) % n = b.val
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

private theorem pairIdx_eta {m n : Nat} (hn : 0 < n) (idx : Fin (m * n)) :
    pairIdx (pairFst idx) (pairSnd hn idx) = idx := by
  apply Fin.ext
  show (idx.val / n) * n + idx.val % n = idx.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod idx.val n

private theorem pairIdx_inj {m n : Nat} {a₁ a₂ : Fin m} {b₁ b₂ : Fin n}
    (h : pairIdx a₁ b₁ = pairIdx a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b₁.isLt
  exact ⟨by rw [← pairFst_pairIdx a₁ b₁, ← pairFst_pairIdx a₂ b₂, h],
         by rw [← pairSnd_pairIdx hn a₁ b₁, ← pairSnd_pairIdx hn a₂ b₂, h]⟩

private theorem monI_monIdx {N : Nat} (i j k : Fin N) : monI (monIdx i j k) = i := by
  unfold monI monIdx; rw [pairFst_pairIdx, pairFst_pairIdx]

private theorem monJ_monIdx {N : Nat} (hN : 0 < N) (i j k : Fin N) :
    monJ hN (monIdx i j k) = j := by
  unfold monJ monIdx; rw [pairFst_pairIdx, pairSnd_pairIdx]

private theorem monK_monIdx {N : Nat} (hN : 0 < N) (i j k : Fin N) :
    monK hN (monIdx i j k) = k := by
  unfold monK monIdx; rw [pairSnd_pairIdx]

private theorem monIdx_eta {N : Nat} (hN : 0 < N) (idx : Fin (N * N * N)) :
    monIdx (monI idx) (monJ hN idx) (monK hN idx) = idx := by
  unfold monIdx monI monJ monK
  rw [pairIdx_eta hN (pairFst idx), pairIdx_eta hN idx]

private theorem monIdx_inj {N : Nat} {i₁ i₂ j₁ j₂ k₁ k₂ : Fin N}
    (h : monIdx i₁ j₁ k₁ = monIdx i₂ j₂ k₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have h1 := pairIdx_inj h
  have h2 := pairIdx_inj h1.1
  exact ⟨h2.1, h2.2, h1.2⟩

/-! Prime divisibility and `natBinom` lemmas -/

private theorem prime_dvd_mul_aux {p : Nat} (hp : IsOddPrime p) :
    ∀ a b, a < p → p ∣ a * b → a = 0 ∨ p ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hdvd
    cases a with
    | zero => exact Or.inl rfl
    | succ a' =>
      by_cases ha1 : a' = 0
      · subst ha1; simp only [Nat.zero_add, Nat.one_mul] at hdvd; exact Or.inr hdvd
      · right
        have hlt : 2 ≤ a' + 1 := by omega
        have hndvd : p % (a' + 1) ≠ 0 := hp.2.2 (a' + 1) hlt ha
        let r := p % (a' + 1)
        have hr_lt : r < a' + 1 := Nat.mod_lt p (Nat.zero_lt_succ a')
        have hr_pos : 0 < r := Nat.pos_of_ne_zero hndvd
        have hdiv : (a' + 1) * (p / (a' + 1)) + r = p := Nat.div_add_mod p (a' + 1)
        have hrb : p ∣ r * b := by
          obtain ⟨k, hk⟩ := hdvd
          have heq : (a' + 1) * (p / (a' + 1)) * b + r * b = p * b := by
            rw [← Nat.add_mul, hdiv]
          have h1 : p ∣ (a' + 1) * (p / (a' + 1)) * b := by
            refine ⟨k * (p / (a' + 1)), ?_⟩
            calc (a' + 1) * (p / (a' + 1)) * b
                = (a' + 1) * b * (p / (a' + 1)) := by
                  rw [Nat.mul_right_comm]
              _ = p * k * (p / (a' + 1)) := by rw [hk]
              _ = p * (k * (p / (a' + 1))) := Nat.mul_assoc _ _ _
          have h2 : p ∣ (a' + 1) * (p / (a' + 1)) * b + r * b := by
            rw [heq]; exact Nat.dvd_mul_right p b
          exact (Nat.dvd_add_right h1).mp h2
        have hres := ih r hr_lt b (Nat.lt_trans hr_lt ha) hrb
        cases hres with
        | inl hr0 => exact absurd hr0 (Nat.ne_of_gt hr_pos)
        | inr hb => exact hb

private theorem prime_dvd_mul {p : Nat} (hp : IsOddPrime p) {a b : Nat} (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hr : p ∣ (a % p) * b := by
    have h1 : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
    have h2 : a * b = p * ((a / p) * b) + (a % p) * b := by
      conv => lhs; rw [h1]
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [h2] at h
    exact (Nat.dvd_add_right (Nat.dvd_mul_right p _)).mp h
  cases prime_dvd_mul_aux hp (a % p) b (Nat.mod_lt a hp0) hr with
  | inl h0 => exact Or.inl (Nat.dvd_iff_mod_eq_zero.mpr h0)
  | inr hb => exact Or.inr hb

private theorem fpMul_eq_zero_iff {p : Nat} (hp : IsOddPrime p) (a b : Fin p) :
    let hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    fpMul a b = fpZero hp0 → a = fpZero hp0 ∨ b = fpZero hp0 := by
  intro hp0 h
  have hmod : (a.val * b.val) % p = 0 := congrArg Fin.val h
  have hdvd : p ∣ a.val * b.val := Nat.dvd_iff_mod_eq_zero.mpr hmod
  cases prime_dvd_mul hp hdvd with
  | inl ha =>
    left; apply Fin.ext
    have := Nat.dvd_iff_mod_eq_zero.mp ha
    rw [Nat.mod_eq_of_lt a.isLt] at this; exact this
  | inr hb =>
    right; apply Fin.ext
    have := Nat.dvd_iff_mod_eq_zero.mp hb
    rw [Nat.mod_eq_of_lt b.isLt] at this; exact this

private theorem natBinom_self (n : Nat) : natBinom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natBinom, ih]
    have hgt : natBinom k (k + 1) = 0 := by
      clear ih
      induction k with
      | zero => rfl
      | succ m ihm =>
        have h1 : ∀ a b, a < b → natBinom a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
          | succ x ihx =>
            intro b hb
            cases b with
            | zero => omega
            | succ y => simp only [natBinom, ihx y (by omega), ihx (y + 1) (by omega), Nat.add_zero]
        exact h1 (m + 1) (m + 2) (by omega)
    rw [hgt, Nat.add_zero]

private theorem natBinom_gt {n k : Nat} (h : n < k) : natBinom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j => simp only [natBinom]; rw [ih (by omega : m < j), ih (by omega : m < j + 1), Nat.add_zero]

private theorem natBinom_one (n : Nat) : natBinom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natBinom, ih, Nat.add_comm]

private theorem natBinom_mul_succ (n k : Nat) :
    (k + 1) * natBinom (n + 1) (k + 1) = (n + 1) * natBinom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ j => simp [natBinom]
  | succ m ih =>
    cases k with
    | zero => simp [natBinom, natBinom_one]; omega
    | succ j =>
      simp only [natBinom]
      have h1 := ih j
      have h2 := ih (j + 1)
      calc (j + 1 + 1) * (natBinom (m + 1) (j + 1) + natBinom (m + 1) (j + 1 + 1))
          = (j + 1) * natBinom (m + 1) (j + 1) + natBinom (m + 1) (j + 1) +
            (j + 1 + 1) * natBinom (m + 1) (j + 1 + 1) := by
              rw [Nat.mul_add, Nat.add_mul (j + 1) 1, Nat.one_mul]
        _ = (m + 1) * natBinom m j + natBinom (m + 1) (j + 1) +
            (m + 1) * natBinom m (j + 1) := by rw [h1, h2]
        _ = (m + 1) * (natBinom m j + natBinom m (j + 1)) + natBinom (m + 1) (j + 1) := by
              rw [Nat.mul_add]; omega
        _ = (m + 1 + 1) * natBinom (m + 1) (j + 1) := by
              simp only [natBinom]; rw [Nat.add_mul (m + 1) 1, Nat.one_mul]

private theorem natBinom_prime_dvd {p k : Nat} (hp : IsOddPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ natBinom p k := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have h := natBinom_mul_succ (p - 1) (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.sub_add_cancel hp1] at h
  have hdvd : p ∣ k * natBinom p k := ⟨natBinom (p - 1) (k - 1), h⟩
  cases prime_dvd_mul hp hdvd with
  | inl hk =>
    have hmod := Nat.dvd_iff_mod_eq_zero.mp hk
    rw [Nat.mod_eq_of_lt hkp] at hmod; omega
  | inr hb => exact hb

private theorem natBinom_vandermonde (a b k : Nat) :
    natBinom (a + b) k = natSum (k + 1) (fun j => natBinom a j * natBinom b (k - j)) := by
  induction b generalizing k with
  | zero =>
    rw [Nat.add_zero]
    rw [natSum_single (Nat.lt_succ_self k)]
    · rw [Nat.sub_self]; simp [natBinom]
    · intro i hi hne
      have hsub : 0 < k - i := by omega
      cases h : k - i with
      | zero => omega
      | succ d => simp [natBinom]
  | succ m ih =>
    cases k with
    | zero => simp [natSum, natBinom]
    | succ r =>
      show natBinom (a + m + 1) (r + 1) = _
      simp only [natBinom]
      rw [ih r, ih (r + 1)]
      -- Split natSum (r + 2) into j = 0 and j = 1..r+1
      rw [natSum_succ_first (r + 1)]
      simp only [Nat.sub_zero]
      -- Also split natSum (r + 1) in `ih (r + 1)`? Wait: `ih (r + 1)` has `natSum (r + 2)`!
      rw [natSum_succ_first (r + 1)]
      simp only [Nat.sub_zero]
      -- Now both have `natBinom a 0 * natBinom (m + 1) (r + 1)` vs `natBinom a 0 * natBinom m (r + 1)`
      -- Let's align the remaining `natSum (r + 1)` sums:
      have htail :
          natSum (r + 1) (fun j => natBinom a j * natBinom m (r - j)) +
          natSum (r + 1) (fun i => natBinom a (i + 1) * natBinom m (r + 1 - (i + 1))) =
          natSum (r + 1) (fun i => natBinom a (i + 1) * natBinom (m + 1) (r + 1 - (i + 1))) +
          natBinom a 0 * natBinom m r := by
        rw [natSum_succ_first r (fun j => natBinom a j * natBinom m (r - j))]
        simp only [Nat.sub_zero]
        have hstep :
            natSum r (fun i => natBinom a (i + 1) * natBinom m (r - (i + 1))) +
            natSum (r + 1) (fun i => natBinom a (i + 1) * natBinom m (r + 1 - (i + 1))) =
            natSum (r + 1) (fun i => natBinom a (i + 1) * natBinom (m + 1) (r + 1 - (i + 1))) := by
          simp only [natSum]
          have hlast : r + 1 - (r + 1) = 0 := Nat.sub_self _
          rw [hlast]
          have heq :
              natSum r (fun i => natBinom a (i + 1) * natBinom m (r - (i + 1))) +
              natSum r (fun i => natBinom a (i + 1) * natBinom m (r + 1 - (i + 1))) =
              natSum r (fun i => natBinom a (i + 1) * natBinom (m + 1) (r + 1 - (i + 1))) := by
            rw [← natSum_add]
            apply natSum_congr
            intro i hi
            have hsub1 : r + 1 - (i + 1) = (r - (i + 1)) + 1 := by omega
            rw [hsub1]
            simp only [natBinom, Nat.mul_add]
          simp only [natBinom]
          omega
        omega
      simp only [natBinom] at htail ⊢
      omega

private theorem natBinom_mul_eq {n b a : Nat} (hab : a ≤ b) (hbn : b ≤ n) :
    natBinom n b * natBinom b a = natBinom n a * natBinom (n - a) (b - a) := by
  induction a generalizing n b with
  | zero => simp [natBinom]
  | succ a' ih =>
    have hn1 : 1 ≤ n := by omega
    have hb1 : 1 ≤ b := by omega
    have hmul : (a' + 1) * (natBinom n b * natBinom b (a' + 1)) =
                (a' + 1) * (natBinom n (a' + 1) * natBinom (n - (a' + 1)) (b - (a' + 1))) := by
      have h1 : (a' + 1) * natBinom b (a' + 1) = b * natBinom (b - 1) a' := by
        have := natBinom_mul_succ (b - 1) a'
        rw [Nat.sub_add_cancel hb1] at this; exact this
      have h2 : (a' + 1) * natBinom n (a' + 1) = n * natBinom (n - 1) a' := by
        have := natBinom_mul_succ (n - 1) a'
        rw [Nat.sub_add_cancel hn1] at this; exact this
      have h3 : b * natBinom n b = n * natBinom (n - 1) (b - 1) := by
        have := natBinom_mul_succ (n - 1) (b - 1)
        rw [Nat.sub_add_cancel hb1, Nat.sub_add_cancel hn1] at this; exact this
      have hrec := ih (n := n - 1) (b := b - 1) (by omega) (by omega)
      have hsub1 : n - 1 - a' = n - (a' + 1) := by omega
      have hsub2 : b - 1 - a' = b - (a' + 1) := by omega
      rw [hsub1, hsub2] at hrec
      calc (a' + 1) * (natBinom n b * natBinom b (a' + 1))
          = natBinom n b * ((a' + 1) * natBinom b (a' + 1)) := by rw [Nat.mul_left_comm]
        _ = natBinom n b * (b * natBinom (b - 1) a') := by rw [h1]
        _ = (b * natBinom n b) * natBinom (b - 1) a' := by rw [Nat.mul_left_comm, Nat.mul_assoc]
        _ = n * (natBinom (n - 1) (b - 1) * natBinom (b - 1) a') := by rw [h3, Nat.mul_assoc]
        _ = n * (natBinom (n - 1) a' * natBinom (n - (a' + 1)) (b - (a' + 1))) := by rw [hrec]
        _ = (n * natBinom (n - 1) a') * natBinom (n - (a' + 1)) (b - (a' + 1)) := by rw [Nat.mul_assoc]
        _ = ((a' + 1) * natBinom n (a' + 1)) * natBinom (n - (a' + 1)) (b - (a' + 1)) := by rw [h2]
        _ = (a' + 1) * (natBinom n (a' + 1) * natBinom (n - (a' + 1)) (b - (a' + 1))) := by rw [Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ a') hmul

private def IsPPowerLike (p N : Nat) : Prop :=
  ∀ j, 0 < j → j < N → p ∣ natBinom N j

private theorem isPPowerLike_prime {p : Nat} (hp : IsOddPrime p) : IsPPowerLike p p :=
  fun _ hj0 hjp => natBinom_prime_dvd hp hj0 hjp

private theorem natBinom_mul_p_mod {p : Nat} (hp : IsOddPrime p) (q j : Nat) :
    natBinom (q * p) j % p = (if j % p = 0 then natBinom q (j / p) else 0) % p := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  induction q generalizing j with
  | zero =>
    simp only [Nat.zero_mul]
    cases j with
    | zero => simp [natBinom]
    | succ j' =>
      simp only [natBinom]
      split
      · next h =>
        have hpos : 0 < (j' + 1) / p := by
          have hge : p ≤ j' + 1 := Nat.le_of_dvd (Nat.zero_lt_succ j') (Nat.dvd_iff_mod_eq_zero.mpr h)
          exact Nat.div_pos hge hp0
        cases hq : (j' + 1) / p with
        | zero => omega
        | succ _ => simp [natBinom]
      · rfl
  | succ q' ih =>
    have hmul : (q' + 1) * p = p + q' * p := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul, natBinom_vandermonde]
    -- Every term with 0 < i < p is divisible by p; every term with i > p is 0!
    -- Only i = 0 (gives natBinom (q'*p) j) and i = p (if p ≤ j, gives natBinom (q'*p) (j - p)) survive mod p!
    by_cases hpj : p ≤ j
    · have hsum_mod :
          natSum (j + 1) (fun i => natBinom p i * natBinom (q' * p) (j - i)) % p =
          (natBinom (q' * p) j + natBinom (q' * p) (j - p)) % p := by
        have hsplit := natSum_split 1 j (fun i => natBinom p i * natBinom (q' * p) (j - i))
        rw [Nat.add_comm 1 j] at hsplit
        rw [hsplit]
        simp only [natSum, Nat.zero_add, Nat.sub_zero, natBinom, Nat.one_mul]
        -- In the remaining sum i = 0..j-1 (representing 1 + i), split at i = p - 1!
        have hrem : natSum j (fun i => natBinom p (1 + i) * natBinom (q' * p) (j - (1 + i))) % p =
            natBinom (q' * p) (j - p) % p := by
          have hsingle : natSum j (fun i => if i = p - 1 then natBinom (q' * p) (j - p) else 0) =
              natBinom (q' * p) (j - p) := by
            rw [natSum_single (by omega : p - 1 < j) _ (fun i _ hne => if_neg hne), if_pos rfl]
          rw [← hsingle]
          apply natSum_mod_congr
          intro i hi
          by_cases hip : i = p - 1
          · subst hip
            rw [if_pos rfl]
            have h1 : 1 + (p - 1) = p := by omega
            rw [h1, natBinom_self, Nat.one_mul]
          · rw [if_neg hip]
            by_cases hlt : 1 + i < p
            · have hdvd : p ∣ natBinom p (1 + i) := natBinom_prime_dvd hp (by omega) hlt
              exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hdvd (Nat.dvd_mul_right _ _))
            · have hgt : p < 1 + i := by omega
              rw [natBinom_gt hgt, Nat.zero_mul]
        rw [Nat.add_mod, hrem, ← Nat.add_mod]
      rw [hsum_mod, Nat.add_mod, ih j, ih (j - p), ← Nat.add_mod]
      have hmod_sub : (j - p) % p = j % p := by
        have h1 : j = (j - p) + p := (Nat.sub_add_cancel hpj).symm
        conv => rhs; rw [h1]
        rw [Nat.add_mod_right]
      rw [hmod_sub]
      split
      · next h0 =>
        have hdiv_sub : j / p = (j - p) / p + 1 := by
          have h1 : j = (j - p) + p := (Nat.sub_add_cancel hpj).symm
          conv => lhs; rw [h1]
          rw [Nat.add_div_right _ hp0]
        rw [hdiv_sub]
        simp only [natBinom, Nat.add_comm]
      · simp
    · have hjlt : j < p := by omega
      have hsum_mod :
          natSum (j + 1) (fun i => natBinom p i * natBinom (q' * p) (j - i)) % p =
          natBinom (q' * p) j % p := by
        have hsingle : natSum (j + 1) (fun i => if i = 0 then natBinom (q' * p) j else 0) =
            natBinom (q' * p) j := by
          rw [natSum_single (Nat.zero_lt_succ j) _ (fun i _ hne => if_neg hne), if_pos rfl]
        rw [← hsingle]
        apply natSum_mod_congr
        intro i hi
        cases i with
        | zero => simp [natBinom]
        | succ i' =>
          rw [if_neg (Nat.succ_ne_zero i')]
          have hdvd := natBinom_prime_dvd hp (Nat.zero_lt_succ i') (by omega)
          exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hdvd (Nat.dvd_mul_right _ _))
      rw [hsum_mod, ih j]
      have hdiv0 : j / p = 0 := Nat.div_eq_of_lt hjlt
      rw [hdiv0]
      split
      · simp [natBinom]
      · rfl

private theorem isPPowerLike_sq {p : Nat} (hp : IsOddPrime p) : IsPPowerLike p (p * p) := by
  intro j hj0 hjp2
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  rw [Nat.dvd_iff_mod_eq_zero, natBinom_mul_p_mod hp p j]
  split
  · next h0 =>
    have hq0 : 0 < j / p := Nat.div_pos (Nat.le_of_dvd hj0 (Nat.dvd_iff_mod_eq_zero.mpr h0)) hp0
    have hqp : j / p < p := Nat.div_lt_of_lt_mul hjp2
    exact Nat.dvd_iff_mod_eq_zero.mp (natBinom_prime_dvd hp hq0 hqp)
  · exact Nat.zero_mod p

private theorem natBinom_dvd_of_ge_N {p N n u : Nat} (hN : IsPPowerLike p N)
    (hn_lo : N ≤ n) (hu : u < N) (hsub : n - N < u) :
    p ∣ natBinom n u := by
  have heq : n = N + (n - N) := (Nat.add_sub_of_le hn_lo).symm
  rw [heq, natBinom_vandermonde]
  apply natSum_dvd
  intro j hj
  cases j with
  | zero =>
    rw [Nat.sub_zero, natBinom_gt hsub, Nat.mul_zero]
    exact Nat.dvd_zero p
  | succ j' =>
    have hlt : j' + 1 < N := by omega
    exact Nat.dvd_trans (hN (j' + 1) (Nat.zero_lt_succ j') hlt) (Nat.dvd_mul_right _ _)

/-!
## Part 1: Coassociativity of `heisenbergCoalg` and `Ext¹` dimensions
-/

private def natHeis (i j k la lb lc ra rb rc : Nat) : Nat :=
  if lc + rc ≤ k then
    let k3 := k - lc - rc
    if k3 ≤ la ∧ k3 ≤ rb ∧ (la - k3) + ra = i ∧ lb + (rb - k3) = j then
      natBinom i (la - k3) * natBinom j lb * natBinom k lc * natBinom (k - lc) rc
    else 0
  else 0

private theorem heisDeltaCoeff_eq_natHeis (p N : Nat) (hp : 0 < p) (hN : 0 < N)
    (m a b : Fin (N * N * N)) :
    heisDeltaCoeff p N hp hN m a b =
    fpOfNat hp (natHeis (monI m).val (monJ hN m).val (monK hN m).val
                        (monI a).val (monJ hN a).val (monK hN a).val
                        (monI b).val (monJ hN b).val (monK hN b).val) := by
  unfold heisDeltaCoeff natHeis
  dsimp only
  split
  · split
    · rfl
    · exact (fpOfNat_zero hp).symm
  · exact (fpOfNat_zero hp).symm

private theorem natHeis_succ_i (i j k la lb lc ra rb rc : Nat) :
    natHeis (i + 1) j k la lb lc ra rb rc =
    (if 0 < la then natHeis i j k (la - 1) lb lc ra rb rc else 0) +
    (if 0 < ra then natHeis i j k la lb lc (ra - 1) rb rc else 0) := by
  unfold natHeis
  by_cases hlc : lc + rc ≤ k
  · simp only [if_pos hlc]
    let k3 := k - lc - rc
    by_cases h1 : k3 ≤ la ∧ k3 ≤ rb ∧ (la - k3) + ra = i + 1 ∧ lb + (rb - k3) = j
    · rw [if_pos h1]
      obtain ⟨h1a, h1b, h1c, h1d⟩ := h1
      by_cases hlak : la = k3
      · have hra : 0 < ra := by omega
        have h_first : (if 0 < la then
            if k3 ≤ la - 1 ∧ k3 ≤ rb ∧ (la - 1 - k3) + ra = i ∧ lb + (rb - k3) = j then
              natBinom i (la - 1 - k3) * natBinom j lb * natBinom k lc * natBinom (k - lc) rc
            else 0 else 0) = 0 := by
          split
          · rw [if_neg (by omega)]
          · rfl
        rw [h_first, Nat.zero_add, if_pos hra, if_pos (by omega)]
        have hsub0 : la - k3 = 0 := by omega
        rw [hsub0]; simp [natBinom]
      · have hla : 0 < la := by omega
        by_cases hra : ra = 0
        · rw [if_pos hla, if_pos (by omega), if_neg (by omega), Nat.add_zero]
          have hsub1 : la - k3 = i + 1 := by omega
          have hsub2 : la - 1 - k3 = i := by omega
          rw [hsub1, hsub2, natBinom_self, natBinom_self, Nat.add_zero]
        · have hra_pos : 0 < ra := by omega
          rw [if_pos hla, if_pos (by omega), if_pos hra_pos, if_pos (by omega)]
          have hsub : la - k3 = (la - 1 - k3) + 1 := by omega
          rw [hsub]
          simp only [natBinom]
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    · rw [if_neg h1]
      have h_first : (if 0 < la then
          if k3 ≤ la - 1 ∧ k3 ≤ rb ∧ (la - 1 - k3) + ra = i ∧ lb + (rb - k3) = j then
            natBinom i (la - 1 - k3) * natBinom j lb * natBinom k lc * natBinom (k - lc) rc
          else 0 else 0) = 0 := by
        split
        · next hla => rw [if_neg (by omega)]
        · rfl
      have h_second : (if 0 < ra then
          if k3 ≤ la ∧ k3 ≤ rb ∧ (la - k3) + (ra - 1) = i ∧ lb + (rb - k3) = j then
            natBinom i (la - k3) * natBinom j lb * natBinom k lc * natBinom (k - lc) rc
          else 0 else 0) = 0 := by
        split
        · next hra => rw [if_neg (by omega)]
        · rfl
      rw [h_first, h_second]
  · simp [hlc]

private theorem natHeis_succ_j (i j k la lb lc ra rb rc : Nat) :
    natHeis i (j + 1) k la lb lc ra rb rc =
    (if 0 < lb then natHeis i j k la (lb - 1) lc ra rb rc else 0) +
    (if 0 < rb then natHeis i j k la lb lc ra (rb - 1) rc else 0) := by
  unfold natHeis
  by_cases hlc : lc + rc ≤ k
  · simp only [if_pos hlc]
    let k3 := k - lc - rc
    by_cases h1 : k3 ≤ la ∧ k3 ≤ rb ∧ (la - k3) + ra = i ∧ lb + (rb - k3) = j + 1
    · rw [if_pos h1]
      obtain ⟨h1a, h1b, h1c, h1d⟩ := h1
      by_cases hlb0 : lb = 0
      · have hrb : 0 < rb := by omega
        rw [if_neg (by omega), Nat.zero_add, if_pos hrb, if_pos (by omega), hlb0]
        simp [natBinom]
      · have hlb : 0 < lb := by omega
        by_cases hrbk : rb = k3
        · have h_second : (if 0 < rb then
              if k3 ≤ la ∧ k3 ≤ rb - 1 ∧ (la - k3) + ra = i ∧ lb + (rb - 1 - k3) = j then
                natBinom i (la - k3) * natBinom j lb * natBinom k lc * natBinom (k - lc) rc
              else 0 else 0) = 0 := by
            split
            · rw [if_neg (by omega)]
            · rfl
          rw [h_second, Nat.add_zero, if_pos hlb, if_pos (by omega)]
          have hlbj : lb = j + 1 := by omega
          rw [hlbj]; simp only [Nat.add_sub_cancel, natBinom_self, Nat.add_zero]
        · have hrb : 0 < rb := by omega
          rw [if_pos hlb, if_pos (by omega), if_pos hrb, if_pos (by omega)]
          have hsub : lb = (lb - 1) + 1 := by omega
          have hbn : natBinom (j + 1) lb = natBinom j (lb - 1) + natBinom j lb := by
            conv => lhs; rw [hsub]
            simp only [natBinom]
            rw [← hsub]
          rw [hbn, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    · rw [if_neg h1]
      have h_first : (if 0 < lb then
          if k3 ≤ la ∧ k3 ≤ rb ∧ (la - k3) + ra = i ∧ (lb - 1) + (rb - k3) = j then
            natBinom i (la - k3) * natBinom j (lb - 1) * natBinom k lc * natBinom (k - lc) rc
          else 0 else 0) = 0 := by
        split
        · next hlb => rw [if_neg (by omega)]
        · rfl
      have h_second : (if 0 < rb then
          if k3 ≤ la ∧ k3 ≤ rb - 1 ∧ (la - k3) + ra = i ∧ lb + (rb - 1 - k3) = j then
            natBinom i (la - k3) * natBinom j lb * natBinom k lc * natBinom (k - lc) rc
          else 0 else 0) = 0 := by
        split
        · next hrb => rw [if_neg (by omega)]
        · rfl
      rw [h_first, h_second]
  · simp [hlc]

private theorem trinom_pascal (k lc rc : Nat) (h : lc + rc ≤ k + 1) :
    natBinom (k + 1) lc * natBinom (k + 1 - lc) rc =
    (if 0 < lc then natBinom k (lc - 1) * natBinom (k - (lc - 1)) rc else 0) +
    (if 0 < rc then natBinom k lc * natBinom (k - lc) (rc - 1) else 0) +
    (if lc + rc ≤ k then natBinom k lc * natBinom (k - lc) rc else 0) := by
  cases lc with
  | zero =>
    simp only [Nat.sub_zero, natBinom, Nat.one_mul, Nat.lt_irrefl, ↓reduceIte, Nat.zero_add]
    cases rc with
    | zero => simp [natBinom]
    | succ r =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, natBinom]
      by_cases hr : r + 1 ≤ k
      · rw [if_pos (by omega)]
      · rw [if_neg (by omega), natBinom_gt (by omega : k < r + 1)]
  | succ l =>
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : k + 1 - (l + 1) = k - l := by omega
    rw [hsub]
    simp only [natBinom, Nat.add_mul]
    by_cases hlk : l + 1 ≤ k
    · have hkl : k - l = (k - (l + 1)) + 1 := by omega
      cases rc with
      | zero =>
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero, natBinom, Nat.mul_one, if_pos hlk]
      | succ r =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
        rw [hkl]
        simp only [natBinom, Nat.mul_add]
        by_cases hlr : l + 1 + (r + 1) ≤ k
        · rw [if_pos hlr]; omega
        · rw [if_neg hlr, natBinom_gt (by omega : k - (l + 1) < r + 1), Nat.mul_zero]; omega
    · have hlt : k < l + 1 := by omega
      rw [natBinom_gt hlt, Nat.zero_mul, Nat.add_zero, if_neg (by omega : ¬ l + 1 + rc ≤ k)]
      split <;> simp

private theorem natHeis_succ_k (i j k la lb lc ra rb rc : Nat) :
    natHeis i j (k + 1) la lb lc ra rb rc =
    (if 0 < lc then natHeis i j k la lb (lc - 1) ra rb rc else 0) +
    (if 0 < rc then natHeis i j k la lb lc ra rb (rc - 1) else 0) +
    (if 0 < la ∧ 0 < rb then natHeis i j k (la - 1) lb lc ra (rb - 1) rc else 0) := by
  unfold natHeis
  by_cases hlc : lc + rc ≤ k + 1
  · rw [if_pos hlc]; dsimp only
    let k3 := k + 1 - lc - rc
    by_cases h1 : k3 ≤ la ∧ k3 ≤ rb ∧ (la - k3) + ra = i ∧ lb + (rb - k3) = j
    · rw [if_pos h1]
      have htri := trinom_pascal k lc rc hlc
      have hT1 : (if 0 < lc then if lc - 1 + rc ≤ k then
            let k3' := k - (lc - 1) - rc
            if k3' ≤ la ∧ k3' ≤ rb ∧ (la - k3') + ra = i ∧ lb + (rb - k3') = j then
              natBinom i (la - k3') * natBinom j lb * natBinom k (lc - 1) * natBinom (k - (lc - 1)) rc
            else 0 else 0 else 0) =
          (natBinom i (la - k3) * natBinom j lb) *
            (if 0 < lc then natBinom k (lc - 1) * natBinom (k - (lc - 1)) rc else 0) := by
        split
        · next hl =>
          rw [if_pos (by omega)]; dsimp only; rw [if_pos (by omega)]
          have heq : k - (lc - 1) - rc = k3 := by omega
          rw [heq, Nat.mul_assoc]
        · simp
      have hT2 : (if 0 < rc then if lc + (rc - 1) ≤ k then
            let k3' := k - lc - (rc - 1)
            if k3' ≤ la ∧ k3' ≤ rb ∧ (la - k3') + ra = i ∧ lb + (rb - k3') = j then
              natBinom i (la - k3') * natBinom j lb * natBinom k lc * natBinom (k - lc) (rc - 1)
            else 0 else 0 else 0) =
          (natBinom i (la - k3) * natBinom j lb) *
            (if 0 < rc then natBinom k lc * natBinom (k - lc) (rc - 1) else 0) := by
        split
        · next hr =>
          rw [if_pos (by omega)]; dsimp only; rw [if_pos (by omega)]
          have heq : k - lc - (rc - 1) = k3 := by omega
          rw [heq, Nat.mul_assoc]
        · simp
      have hT3 : (if 0 < la ∧ 0 < rb then if lc + rc ≤ k then
            let k3' := k - lc - rc
            if k3' ≤ la - 1 ∧ k3' ≤ rb - 1 ∧ (la - 1 - k3') + ra = i ∧ lb + (rb - 1 - k3') = j then
              natBinom i (la - 1 - k3') * natBinom j lb * natBinom k lc * natBinom (k - lc) rc
            else 0 else 0 else 0) =
          (natBinom i (la - k3) * natBinom j lb) *
            (if lc + rc ≤ k then natBinom k lc * natBinom (k - lc) rc else 0) := by
        by_cases hle : lc + rc ≤ k
        · have hpos : 0 < la ∧ 0 < rb := by omega
          rw [if_pos hpos, if_pos hle, if_pos hle]; dsimp only; rw [if_pos (by omega)]
          have heq : la - 1 - (k - lc - rc) = la - k3 := by omega
          rw [heq, Nat.mul_assoc]
        · simp [hle]
      rw [hT1, hT2, hT3, ← Nat.mul_add, ← Nat.mul_add, ← htri, Nat.mul_assoc]
    · rw [if_neg h1]
      have hT1 : (if 0 < lc then if lc - 1 + rc ≤ k then
            let k3' := k - (lc - 1) - rc
            if k3' ≤ la ∧ k3' ≤ rb ∧ (la - k3') + ra = i ∧ lb + (rb - k3') = j then
              natBinom i (la - k3') * natBinom j lb * natBinom k (lc - 1) * natBinom (k - (lc - 1)) rc
            else 0 else 0 else 0) = 0 := by
        split
        · next hl => rw [if_pos (by omega)]; dsimp only; rw [if_neg (by omega)]
        · rfl
      have hT2 : (if 0 < rc then if lc + (rc - 1) ≤ k then
            let k3' := k - lc - (rc - 1)
            if k3' ≤ la ∧ k3' ≤ rb ∧ (la - k3') + ra = i ∧ lb + (rb - k3') = j then
              natBinom i (la - k3') * natBinom j lb * natBinom k lc * natBinom (k - lc) (rc - 1)
            else 0 else 0 else 0) = 0 := by
        split
        · next hr => rw [if_pos (by omega)]; dsimp only; rw [if_neg (by omega)]
        · rfl
      have hT3 : (if 0 < la ∧ 0 < rb then if lc + rc ≤ k then
            let k3' := k - lc - rc
            if k3' ≤ la - 1 ∧ k3' ≤ rb - 1 ∧ (la - 1 - k3') + ra = i ∧ lb + (rb - 1 - k3') = j then
              natBinom i (la - 1 - k3') * natBinom j lb * natBinom k lc * natBinom (k - lc) rc
            else 0 else 0 else 0) = 0 := by
        split
        · next hpos =>
          split
          · next hle => dsimp only; rw [if_neg (by omega)]
          · rfl
        · rfl
      rw [hT1, hT2, hT3]
  · rw [if_neg hlc]
    have hT1 : (if 0 < lc then if lc - 1 + rc ≤ k then
          let k3' := k - (lc - 1) - rc
          if k3' ≤ la ∧ k3' ≤ rb ∧ (la - k3') + ra = i ∧ lb + (rb - k3') = j then
            natBinom i (la - k3') * natBinom j lb * natBinom k (lc - 1) * natBinom (k - (lc - 1)) rc
          else 0 else 0 else 0) = 0 := by
      split
      · next hl => rw [if_neg (by omega)]
      · rfl
    have hT2 : (if 0 < rc then if lc + (rc - 1) ≤ k then
          let k3' := k - lc - (rc - 1)
          if k3' ≤ la ∧ k3' ≤ rb ∧ (la - k3') + ra = i ∧ lb + (rb - k3') = j then
            natBinom i (la - k3') * natBinom j lb * natBinom k lc * natBinom (k - lc) (rc - 1)
          else 0 else 0 else 0) = 0 := by
      split
      · next hr => rw [if_neg (by omega)]
      · rfl
    have hT3 : (if 0 < la ∧ 0 < rb then if lc + rc ≤ k then
          let k3' := k - lc - rc
          if k3' ≤ la - 1 ∧ k3' ≤ rb - 1 ∧ (la - 1 - k3') + ra = i ∧ lb + (rb - 1 - k3') = j then
            natBinom i (la - 1 - k3') * natBinom j lb * natBinom k lc * natBinom (k - lc) rc
          else 0 else 0 else 0) = 0 := by
      split
      · rw [if_neg (by omega)]
      · rfl
    rw [hT1, hT2, hT3]

private theorem natSum_shift_pred {B : Nat} (hB : 0 < B) (f : Nat → Nat) (hlast : f (B - 1) = 0) :
    natSum B (fun x => if 0 < x then f (x - 1) else 0) = natSum B f := by
  cases B with
  | zero => omega
  | succ m =>
    rw [natSum_succ_first]
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.zero_add, Nat.add_sub_cancel]
    simp only [natSum, Nat.add_sub_cancel] at hlast ⊢
    rw [hlast, Nat.add_zero]
    exact natSum_congr (fun i _ => by rw [if_pos (Nat.zero_lt_succ i)])

private def natHeisLHS (B i j k a1 a2 a3 b1 b2 b3 c1 c2 c3 : Nat) : Nat :=
  natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
    natHeis i j k x1 x2 x3 c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3)))

private def natHeisRHS (B i j k a1 a2 a3 b1 b2 b3 c1 c2 c3 : Nat) : Nat :=
  natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
    natHeis i j k a1 a2 a3 y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3)))

private theorem natHeis_eq_zero_of_gt_x1 {i j k la lb lc ra rb rc : Nat}
    (h : la + ra < i) : natHeis i j k la lb lc ra rb rc = 0 := by
  unfold natHeis; by_cases hle : lc + rc ≤ k
  · rw [if_pos hle]; dsimp only; rw [if_neg (by omega)]
  · rw [if_neg hle]

private theorem natHeis_eq_zero_of_gt_x2 {i j k la lb lc ra rb rc : Nat}
    (h : lb + rb < j) : natHeis i j k la lb lc ra rb rc = 0 := by
  unfold natHeis; by_cases hle : lc + rc ≤ k
  · rw [if_pos hle]; dsimp only; rw [if_neg (by omega)]
  · rw [if_neg hle]

private theorem natHeis_eq_zero_of_gt_x3 {i j k la lb lc ra rb rc : Nat}
    (h : k < lc + rc) : natHeis i j k la lb lc ra rb rc = 0 := by
  unfold natHeis; rw [if_neg (by omega)]

private theorem natHeis_coassoc {B : Nat} (i j k a1 a2 a3 b1 b2 b3 c1 c2 c3 : Nat)
    (hB1 : a1 + b1 + 1 < B) (hB2 : a2 + b2 + 1 < B)
    (hB3 : b1 + c1 + 1 < B) (hB4 : b2 + c2 + 1 < B) (hBk : k + 1 < B) :
    natHeisLHS B i j k a1 a2 a3 b1 b2 b3 c1 c2 c3 =
    natHeisRHS B i j k a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
  induction k generalizing a1 a2 a3 b1 b2 b3 c1 c2 c3 with
  | zero =>
    unfold natHeisLHS natHeisRHS
    -- Only x1 = a1 + b1, x2 = a2 + b2, x3 = 0 survives in LHS; y1 = b1 + c1, y2 = b2 + c2, y3 = 0 in RHS
    have hL : natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
        natHeis i j 0 x1 x2 x3 c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3))) =
        natHeis i j 0 (a1 + b1) (a2 + b2) 0 c1 c2 c3 * natHeis (a1 + b1) (a2 + b2) 0 a1 a2 a3 b1 b2 b3 := by
      rw [natSum_single (by omega : a1 + b1 < B)]
      · rw [natSum_single (by omega : a2 + b2 < B)]
        · rw [natSum_single (by omega : 0 < B)]
          intro x3 _ hx3
          have h0 : natHeis i j 0 (a1 + b1) (a2 + b2) x3 c1 c2 c3 = 0 := by
            unfold natHeis; rw [if_neg (by omega)]
          rw [h0, Nat.zero_mul]
        · intro x2 _ hx2
          rw [natSum_congr (g := fun _ => 0) (fun x3 _ => by
            by_cases hx3 : x3 = 0
            · subst hx3
              have h0 : natHeis (a1 + b1) x2 0 a1 a2 a3 b1 b2 b3 = 0 := by
                unfold natHeis; split
                · dsimp only; rw [if_neg (by omega)]
                · rfl
              rw [h0, Nat.mul_zero]
            · have h0 : natHeis i j 0 (a1 + b1) x2 x3 c1 c2 c3 = 0 := by
                unfold natHeis; rw [if_neg (by omega)]
              rw [h0, Nat.zero_mul]), natSum_zero]
      · intro x1 _ hx1
        rw [natSum_congr (g := fun _ => 0) (fun x2 _ => by
          rw [natSum_congr (g := fun _ => 0) (fun x3 _ => by
            by_cases hx3 : x3 = 0
            · subst hx3
              have h0 : natHeis x1 x2 0 a1 a2 a3 b1 b2 b3 = 0 := by
                unfold natHeis; split
                · dsimp only; rw [if_neg (by omega)]
                · rfl
              rw [h0, Nat.mul_zero]
            · have h0 : natHeis i j 0 x1 x2 x3 c1 c2 c3 = 0 := by
                unfold natHeis; rw [if_neg (by omega)]
              rw [h0, Nat.zero_mul]), natSum_zero]), natSum_zero]
    have hR : natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
        natHeis i j 0 a1 a2 a3 y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3))) =
        natHeis i j 0 a1 a2 a3 (b1 + c1) (b2 + c2) 0 * natHeis (b1 + c1) (b2 + c2) 0 b1 b2 b3 c1 c2 c3 := by
      rw [natSum_single (by omega : b1 + c1 < B)]
      · rw [natSum_single (by omega : b2 + c2 < B)]
        · rw [natSum_single (by omega : 0 < B)]
          intro y3 _ hy3
          have h0 : natHeis i j 0 a1 a2 a3 (b1 + c1) (b2 + c2) y3 = 0 := by
            unfold natHeis; rw [if_neg (by omega)]
          rw [h0, Nat.zero_mul]
        · intro y2 _ hy2
          rw [natSum_congr (g := fun _ => 0) (fun y3 _ => by
            by_cases hy3 : y3 = 0
            · subst hy3
              have h0 : natHeis (b1 + c1) y2 0 b1 b2 b3 c1 c2 c3 = 0 := by
                unfold natHeis; split
                · dsimp only; rw [if_neg (by omega)]
                · rfl
              rw [h0, Nat.mul_zero]
            · have h0 : natHeis i j 0 a1 a2 a3 (b1 + c1) y2 y3 = 0 := by
                unfold natHeis; rw [if_neg (by omega)]
              rw [h0, Nat.zero_mul]), natSum_zero]
      · intro y1 _ hy1
        rw [natSum_congr (g := fun _ => 0) (fun y2 _ => by
          rw [natSum_congr (g := fun _ => 0) (fun y3 _ => by
            by_cases hy3 : y3 = 0
            · subst hy3
              have h0 : natHeis y1 y2 0 b1 b2 b3 c1 c2 c3 = 0 := by
                unfold natHeis; split
                · dsimp only; rw [if_neg (by omega)]
                · rfl
              rw [h0, Nat.mul_zero]
            · have h0 : natHeis i j 0 a1 a2 a3 y1 y2 y3 = 0 := by
                unfold natHeis; rw [if_neg (by omega)]
              rw [h0, Nat.zero_mul]), natSum_zero]), natSum_zero]
    rw [hL, hR]
    unfold natHeis
    by_cases hcond : a3 = 0 ∧ b3 = 0 ∧ c3 = 0 ∧ a1 + b1 + c1 = i ∧ a2 + b2 + c2 = j
    · obtain ⟨ha3, hb3, hc3, h1, h2⟩ := hcond
      subst ha3; subst hb3; subst hc3
      simp only [Nat.add_zero, Nat.le_refl, ↓reduceIte, Nat.sub_zero, Nat.zero_le, true_and,
                 natBinom, Nat.mul_one]
      rw [if_pos ⟨h1, h2⟩, if_pos (by omega)]
      have hbi : natBinom i (a1 + b1) * natBinom (a1 + b1) a1 =
                 natBinom i a1 * natBinom (b1 + c1) b1 := by
        have h := natBinom_mul_eq (n := i) (b := a1 + b1) (a := a1) (by omega) (by omega)
        have hsub1 : i - a1 = b1 + c1 := by omega
        have hsub2 : a1 + b1 - a1 = b1 := by omega
        rw [hsub1, hsub2] at h; exact h
      have hbj : natBinom j (a2 + b2) * natBinom (a2 + b2) a2 =
                 natBinom j a2 * natBinom (b2 + c2) b2 := by
        have h := natBinom_mul_eq (n := j) (b := a2 + b2) (a := a2) (by omega) (by omega)
        have hsub1 : j - a2 = b2 + c2 := by omega
        have hsub2 : a2 + b2 - a2 = b2 := by omega
        rw [hsub1, hsub2] at h; exact h
      calc natBinom i (a1 + b1) * natBinom j (a2 + b2) * (natBinom (a1 + b1) a1 * natBinom (a2 + b2) a2)
          = (natBinom i (a1 + b1) * natBinom (a1 + b1) a1) * (natBinom j (a2 + b2) * natBinom (a2 + b2) a2) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (natBinom j (a2 + b2)), ← Nat.mul_assoc]
        _ = (natBinom i a1 * natBinom (b1 + c1) b1) * (natBinom j a2 * natBinom (b2 + c2) b2) := by
            rw [hbi, hbj]
        _ = natBinom i a1 * natBinom j a2 * (natBinom (b1 + c1) b1 * natBinom (b2 + c2) b2) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (natBinom (b1 + c1) b1), ← Nat.mul_assoc]
    · have hL0 : (if 0 + c3 ≤ 0 then if 0 - 0 - c3 ≤ a1 + b1 ∧ 0 - 0 - c3 ≤ c2 ∧
            a1 + b1 - (0 - 0 - c3) + c1 = i ∧ a2 + b2 + (c2 - (0 - 0 - c3)) = j then
            natBinom i (a1 + b1 - (0 - 0 - c3)) * natBinom j (a2 + b2) * natBinom 0 0 * natBinom (0 - 0) c3
            else 0 else 0) *
          (if a3 + b3 ≤ 0 then if 0 - a3 - b3 ≤ a1 ∧ 0 - a3 - b3 ≤ b2 ∧
            a1 - (0 - a3 - b3) + b1 = a1 + b1 ∧ a2 + (b2 - (0 - a3 - b3)) = a2 + b2 then
            natBinom (a1 + b1) (a1 - (0 - a3 - b3)) * natBinom (a2 + b2) a2 * natBinom 0 a3 * natBinom (0 - a3) b3
            else 0 else 0) = 0 := by
        split
        · split
          · split
            · split
              · omega
              · simp
            · simp
          · simp
        · simp
      have hR0 : (if a3 + 0 ≤ 0 then if 0 - a3 - 0 ≤ a1 ∧ 0 - a3 - 0 ≤ b2 + c2 ∧
            a1 - (0 - a3 - 0) + (b1 + c1) = i ∧ a2 + (b2 + c2 - (0 - a3 - 0)) = j then
            natBinom i (a1 - (0 - a3 - 0)) * natBinom j a2 * natBinom 0 a3 * natBinom (0 - a3) 0
            else 0 else 0) *
          (if b3 + c3 ≤ 0 then if 0 - b3 - c3 ≤ b1 ∧ 0 - b3 - c3 ≤ c2 ∧
            b1 - (0 - b3 - c3) + c1 = b1 + c1 ∧ b2 + (c2 - (0 - b3 - c3)) = b2 + c2 then
            natBinom (b1 + c1) (b1 - (0 - b3 - c3)) * natBinom (b2 + c2) b2 * natBinom 0 b3 * natBinom (0 - b3) c3
            else 0 else 0) = 0 := by
        split
        · split
          · split
            · split
              · omega
              · simp
            · simp
          · simp
        · simp
      rw [hL0, hR0]
  | succ k' ih =>
    have hL_split : natHeisLHS B i j (k' + 1) a1 a2 a3 b1 b2 b3 c1 c2 c3 =
        (if 0 < a3 then natHeisLHS B i j k' a1 a2 (a3 - 1) b1 b2 b3 c1 c2 c3 else 0) +
        (if 0 < b3 then natHeisLHS B i j k' a1 a2 a3 b1 b2 (b3 - 1) c1 c2 c3 else 0) +
        (if 0 < c3 then natHeisLHS B i j k' a1 a2 a3 b1 b2 b3 c1 c2 (c3 - 1) else 0) +
        (if 0 < a1 ∧ 0 < b2 then natHeisLHS B i j k' (a1 - 1) a2 a3 b1 (b2 - 1) b3 c1 c2 c3 else 0) +
        (if 0 < a1 ∧ 0 < c2 then natHeisLHS B i j k' (a1 - 1) a2 a3 b1 b2 b3 c1 (c2 - 1) c3 else 0) +
        (if 0 < b1 ∧ 0 < c2 then natHeisLHS B i j k' a1 a2 a3 (b1 - 1) b2 b3 c1 (c2 - 1) c3 else 0) := by
      have hstep : ∀ x1 x2 x3,
          natHeis i j (k' + 1) x1 x2 x3 c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 =
          (if 0 < x3 then natHeis i j k' x1 x2 (x3 - 1) c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 else 0) +
          (if 0 < c3 then natHeis i j k' x1 x2 x3 c1 c2 (c3 - 1) * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 else 0) +
          (if 0 < x1 ∧ 0 < c2 then natHeis i j k' (x1 - 1) x2 x3 c1 (c2 - 1) c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 else 0) := by
        intro x1 x2 x3
        rw [natHeis_succ_k, Nat.add_mul, Nat.add_mul]
        congr 1; · congr 1 <;> split <;> simp
        · split <;> simp
      have h0 : natHeisLHS B i j (k' + 1) a1 a2 a3 b1 b2 b3 c1 c2 c3 =
          natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
            if 0 < x3 then natHeis i j k' x1 x2 (x3 - 1) c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 else 0))) +
          natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
            if 0 < c3 then natHeis i j k' x1 x2 x3 c1 c2 (c3 - 1) * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 else 0))) +
          natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
            if 0 < x1 ∧ 0 < c2 then natHeis i j k' (x1 - 1) x2 x3 c1 (c2 - 1) c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 else 0))) := by
        unfold natHeisLHS; simp only [hstep, natSum_add]
      have h1 : natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
            if 0 < x3 then natHeis i j k' x1 x2 (x3 - 1) c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 else 0))) =
          (if 0 < a3 then natHeisLHS B i j k' a1 a2 (a3 - 1) b1 b2 b3 c1 c2 c3 else 0) +
          (if 0 < b3 then natHeisLHS B i j k' a1 a2 a3 b1 b2 (b3 - 1) c1 c2 c3 else 0) +
          (if 0 < a1 ∧ 0 < b2 then natHeisLHS B i j k' (a1 - 1) a2 a3 b1 (b2 - 1) b3 c1 c2 c3 else 0) := by
        have hinner : ∀ x1 x2,
            natSum B (fun x3 => if 0 < x3 then natHeis i j k' x1 x2 (x3 - 1) c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 else 0) =
            natSum B (fun x3 => natHeis i j k' x1 x2 x3 c1 c2 c3 * natHeis x1 x2 (x3 + 1) a1 a2 a3 b1 b2 b3) := by
          intro x1 x2
          have hsh := natSum_shift_pred (by omega : 0 < B)
            (fun x3 => natHeis i j k' x1 x2 x3 c1 c2 c3 * natHeis x1 x2 (x3 + 1) a1 a2 a3 b1 b2 b3)
            (by rw [natHeis_eq_zero_of_gt_x3 (by omega), Nat.zero_mul])
          rw [← hsh]
          apply natSum_congr; intro x3 _; split
          · next hx => rw [Nat.sub_add_cancel (by omega : 1 ≤ x3)]
          · rfl
        simp only [hinner, natHeis_succ_k, Nat.mul_add, natSum_add]
        unfold natHeisLHS
        congr 1
        · congr 1
          · by_cases h : 0 < a3 <;> simp [h, natSum_zero]
          · by_cases h : 0 < b3 <;> simp [h, natSum_zero]
        · by_cases h : 0 < a1 ∧ 0 < b2 <;> simp [h, natSum_zero]
      have h2 : natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
            if 0 < c3 then natHeis i j k' x1 x2 x3 c1 c2 (c3 - 1) * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 else 0))) =
          (if 0 < c3 then natHeisLHS B i j k' a1 a2 a3 b1 b2 b3 c1 c2 (c3 - 1) else 0) := by
        unfold natHeisLHS; by_cases h : 0 < c3 <;> simp [h, natSum_zero]
      have h3 : natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
            if 0 < x1 ∧ 0 < c2 then natHeis i j k' (x1 - 1) x2 x3 c1 (c2 - 1) c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 else 0))) =
          (if 0 < a1 ∧ 0 < c2 then natHeisLHS B i j k' (a1 - 1) a2 a3 b1 b2 b3 c1 (c2 - 1) c3 else 0) +
          (if 0 < b1 ∧ 0 < c2 then natHeisLHS B i j k' a1 a2 a3 (b1 - 1) b2 b3 c1 (c2 - 1) c3 else 0) := by
        by_cases hc2 : 0 < c2
        · have hsh := natSum_shift_pred (by omega : 0 < B)
            (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
              natHeis i j k' x1 x2 x3 c1 (c2 - 1) c3 * natHeis (x1 + 1) x2 x3 a1 a2 a3 b1 b2 b3)))
            (by
              rw [natSum_congr (g := fun _ => 0) (fun x2 _ => by
                rw [natSum_congr (g := fun _ => 0) (fun x3 _ => by
                  rw [natHeis_eq_zero_of_gt_x1 (by omega : a1 + b1 < B - 1 + 1), Nat.mul_zero]), natSum_zero]), natSum_zero])
          have hrew : natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
                if 0 < x1 ∧ 0 < c2 then natHeis i j k' (x1 - 1) x2 x3 c1 (c2 - 1) c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 else 0))) =
              natSum B (fun x1 => if 0 < x1 then natSum B (fun x2 => natSum B (fun x3 =>
                natHeis i j k' (x1 - 1) x2 x3 c1 (c2 - 1) c3 * natHeis (x1 - 1 + 1) x2 x3 a1 a2 a3 b1 b2 b3)) else 0) := by
            apply natSum_congr; intro x1 _
            by_cases hx1 : 0 < x1
            · rw [if_pos hx1]; apply natSum_congr; intro x2 _; apply natSum_congr; intro x3 _
              rw [if_pos ⟨hx1, hc2⟩, Nat.sub_add_cancel (by omega : 1 ≤ x1)]
            · rw [if_neg hx1]; simp [hx1, natSum_zero]
          rw [hrew, hsh]
          simp only [natHeis_succ_i, Nat.mul_add, natSum_add]
          unfold natHeisLHS
          congr 1
          · by_cases ha1 : 0 < a1
            · rw [if_pos ⟨ha1, hc2⟩]; simp [ha1]
            · rw [if_neg (by omega)]; simp [ha1, natSum_zero]
          · by_cases hb1 : 0 < b1
            · rw [if_pos ⟨hb1, hc2⟩]; simp [hb1]
            · rw [if_neg (by omega)]; simp [hb1, natSum_zero]
        · rw [if_neg (by omega), if_neg (by omega), Nat.add_zero]
          simp [hc2, natSum_zero]
      rw [h0, h1, h2, h3]; omega
    have hR_split : natHeisRHS B i j (k' + 1) a1 a2 a3 b1 b2 b3 c1 c2 c3 =
        (if 0 < a3 then natHeisRHS B i j k' a1 a2 (a3 - 1) b1 b2 b3 c1 c2 c3 else 0) +
        (if 0 < b3 then natHeisRHS B i j k' a1 a2 a3 b1 b2 (b3 - 1) c1 c2 c3 else 0) +
        (if 0 < c3 then natHeisRHS B i j k' a1 a2 a3 b1 b2 b3 c1 c2 (c3 - 1) else 0) +
        (if 0 < a1 ∧ 0 < b2 then natHeisRHS B i j k' (a1 - 1) a2 a3 b1 (b2 - 1) b3 c1 c2 c3 else 0) +
        (if 0 < a1 ∧ 0 < c2 then natHeisRHS B i j k' (a1 - 1) a2 a3 b1 b2 b3 c1 (c2 - 1) c3 else 0) +
        (if 0 < b1 ∧ 0 < c2 then natHeisRHS B i j k' a1 a2 a3 (b1 - 1) b2 b3 c1 (c2 - 1) c3 else 0) := by
      have hstep : ∀ y1 y2 y3,
          natHeis i j (k' + 1) a1 a2 a3 y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 =
          (if 0 < a3 then natHeis i j k' a1 a2 (a3 - 1) y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 else 0) +
          (if 0 < y3 then natHeis i j k' a1 a2 a3 y1 y2 (y3 - 1) * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 else 0) +
          (if 0 < a1 ∧ 0 < y2 then natHeis i j k' (a1 - 1) a2 a3 y1 (y2 - 1) y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 else 0) := by
        intro y1 y2 y3
        rw [natHeis_succ_k, Nat.add_mul, Nat.add_mul]
        congr 1; · congr 1 <;> split <;> simp
        · split <;> simp
      have h0 : natHeisRHS B i j (k' + 1) a1 a2 a3 b1 b2 b3 c1 c2 c3 =
          natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
            if 0 < a3 then natHeis i j k' a1 a2 (a3 - 1) y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 else 0))) +
          natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
            if 0 < y3 then natHeis i j k' a1 a2 a3 y1 y2 (y3 - 1) * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 else 0))) +
          natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
            if 0 < a1 ∧ 0 < y2 then natHeis i j k' (a1 - 1) a2 a3 y1 (y2 - 1) y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 else 0))) := by
        unfold natHeisRHS; simp only [hstep, natSum_add]
      have h1 : natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
            if 0 < a3 then natHeis i j k' a1 a2 (a3 - 1) y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 else 0))) =
          (if 0 < a3 then natHeisRHS B i j k' a1 a2 (a3 - 1) b1 b2 b3 c1 c2 c3 else 0) := by
        unfold natHeisRHS; by_cases h : 0 < a3 <;> simp [h, natSum_zero]
      have h2 : natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
            if 0 < y3 then natHeis i j k' a1 a2 a3 y1 y2 (y3 - 1) * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 else 0))) =
          (if 0 < b3 then natHeisRHS B i j k' a1 a2 a3 b1 b2 (b3 - 1) c1 c2 c3 else 0) +
          (if 0 < c3 then natHeisRHS B i j k' a1 a2 a3 b1 b2 b3 c1 c2 (c3 - 1) else 0) +
          (if 0 < b1 ∧ 0 < c2 then natHeisRHS B i j k' a1 a2 a3 (b1 - 1) b2 b3 c1 (c2 - 1) c3 else 0) := by
        have hinner : ∀ y1 y2,
            natSum B (fun y3 => if 0 < y3 then natHeis i j k' a1 a2 a3 y1 y2 (y3 - 1) * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 else 0) =
            natSum B (fun y3 => natHeis i j k' a1 a2 a3 y1 y2 y3 * natHeis y1 y2 (y3 + 1) b1 b2 b3 c1 c2 c3) := by
          intro y1 y2
          have hsh := natSum_shift_pred (by omega : 0 < B)
            (fun y3 => natHeis i j k' a1 a2 a3 y1 y2 y3 * natHeis y1 y2 (y3 + 1) b1 b2 b3 c1 c2 c3)
            (by rw [natHeis_eq_zero_of_gt_x3 (by omega), Nat.zero_mul])
          rw [← hsh]
          apply natSum_congr; intro y3 _; split
          · next hy => rw [Nat.sub_add_cancel (by omega : 1 ≤ y3)]
          · rfl
        simp only [hinner, natHeis_succ_k, Nat.mul_add, natSum_add]
        unfold natHeisRHS
        congr 1
        · congr 1
          · by_cases h : 0 < b3 <;> simp [h, natSum_zero]
          · by_cases h : 0 < c3 <;> simp [h, natSum_zero]
        · by_cases h : 0 < b1 ∧ 0 < c2 <;> simp [h, natSum_zero]
      have h3 : natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
            if 0 < a1 ∧ 0 < y2 then natHeis i j k' (a1 - 1) a2 a3 y1 (y2 - 1) y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 else 0))) =
          (if 0 < a1 ∧ 0 < b2 then natHeisRHS B i j k' (a1 - 1) a2 a3 b1 (b2 - 1) b3 c1 c2 c3 else 0) +
          (if 0 < a1 ∧ 0 < c2 then natHeisRHS B i j k' (a1 - 1) a2 a3 b1 b2 b3 c1 (c2 - 1) c3 else 0) := by
        by_cases ha1 : 0 < a1
        · have hinner : ∀ y1,
              natSum B (fun y2 => natSum B (fun y3 =>
                if 0 < a1 ∧ 0 < y2 then natHeis i j k' (a1 - 1) a2 a3 y1 (y2 - 1) y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 else 0)) =
              natSum B (fun y2 => natSum B (fun y3 =>
                natHeis i j k' (a1 - 1) a2 a3 y1 y2 y3 * natHeis y1 (y2 + 1) y3 b1 b2 b3 c1 c2 c3)) := by
            intro y1
            have hsh := natSum_shift_pred (by omega : 0 < B)
              (fun y2 => natSum B (fun y3 =>
                natHeis i j k' (a1 - 1) a2 a3 y1 y2 y3 * natHeis y1 (y2 + 1) y3 b1 b2 b3 c1 c2 c3))
              (by
                rw [natSum_congr (g := fun _ => 0) (fun y3 _ => by
                  rw [natHeis_eq_zero_of_gt_x2 (by omega : b2 + c2 < B - 1 + 1), Nat.mul_zero]), natSum_zero])
            rw [← hsh]
            apply natSum_congr; intro y2 _
            by_cases hy2 : 0 < y2
            · rw [if_pos hy2]; apply natSum_congr; intro y3 _
              rw [if_pos ⟨ha1, hy2⟩, Nat.sub_add_cancel (by omega : 1 ≤ y2)]
            · rw [if_neg hy2]; simp [hy2, natSum_zero]
          simp only [hinner, natHeis_succ_j, Nat.mul_add, natSum_add]
          unfold natHeisRHS
          congr 1
          · by_cases hb2 : 0 < b2
            · rw [if_pos ⟨ha1, hb2⟩]; simp [hb2]
            · rw [if_neg (by omega)]; simp [hb2, natSum_zero]
          · by_cases hc2 : 0 < c2
            · rw [if_pos ⟨ha1, hc2⟩]; simp [hc2]
            · rw [if_neg (by omega)]; simp [hc2, natSum_zero]
        · rw [if_neg (by omega), if_neg (by omega), Nat.add_zero]
          simp [ha1, natSum_zero]
      rw [h0, h1, h2, h3]; omega
    rw [hL_split, hR_split]
    have hih1 : (if 0 < a3 then natHeisLHS B i j k' a1 a2 (a3 - 1) b1 b2 b3 c1 c2 c3 else 0) =
                (if 0 < a3 then natHeisRHS B i j k' a1 a2 (a3 - 1) b1 b2 b3 c1 c2 c3 else 0) := by
      split
      · exact ih a1 a2 (a3 - 1) b1 b2 b3 c1 c2 c3 (by omega) (by omega) (by omega) (by omega) (by omega)
      · rfl
    have hih2 : (if 0 < b3 then natHeisLHS B i j k' a1 a2 a3 b1 b2 (b3 - 1) c1 c2 c3 else 0) =
                (if 0 < b3 then natHeisRHS B i j k' a1 a2 a3 b1 b2 (b3 - 1) c1 c2 c3 else 0) := by
      split
      · exact ih a1 a2 a3 b1 b2 (b3 - 1) c1 c2 c3 (by omega) (by omega) (by omega) (by omega) (by omega)
      · rfl
    have hih3 : (if 0 < c3 then natHeisLHS B i j k' a1 a2 a3 b1 b2 b3 c1 c2 (c3 - 1) else 0) =
                (if 0 < c3 then natHeisRHS B i j k' a1 a2 a3 b1 b2 b3 c1 c2 (c3 - 1) else 0) := by
      split
      · exact ih a1 a2 a3 b1 b2 b3 c1 c2 (c3 - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rfl
    have hih4 : (if 0 < a1 ∧ 0 < b2 then natHeisLHS B i j k' (a1 - 1) a2 a3 b1 (b2 - 1) b3 c1 c2 c3 else 0) =
                (if 0 < a1 ∧ 0 < b2 then natHeisRHS B i j k' (a1 - 1) a2 a3 b1 (b2 - 1) b3 c1 c2 c3 else 0) := by
      split
      · exact ih (a1 - 1) a2 a3 b1 (b2 - 1) b3 c1 c2 c3 (by omega) (by omega) (by omega) (by omega) (by omega)
      · rfl
    have hih5 : (if 0 < a1 ∧ 0 < c2 then natHeisLHS B i j k' (a1 - 1) a2 a3 b1 b2 b3 c1 (c2 - 1) c3 else 0) =
                (if 0 < a1 ∧ 0 < c2 then natHeisRHS B i j k' (a1 - 1) a2 a3 b1 b2 b3 c1 (c2 - 1) c3 else 0) := by
      split
      · exact ih (a1 - 1) a2 a3 b1 b2 b3 c1 (c2 - 1) c3 (by omega) (by omega) (by omega) (by omega) (by omega)
      · rfl
    have hih6 : (if 0 < b1 ∧ 0 < c2 then natHeisLHS B i j k' a1 a2 a3 (b1 - 1) b2 b3 c1 (c2 - 1) c3 else 0) =
                (if 0 < b1 ∧ 0 < c2 then natHeisRHS B i j k' a1 a2 a3 (b1 - 1) b2 b3 c1 (c2 - 1) c3 else 0) := by
      split
      · exact ih a1 a2 a3 (b1 - 1) b2 b3 c1 (c2 - 1) c3 (by omega) (by omega) (by omega) (by omega) (by omega)
      · rfl
    rw [hih1, hih2, hih3, hih4, hih5, hih6]

/-! `IsCoalg` for `heisenbergCoalg p N` whenever `IsPPowerLike p N` -/

private theorem natHeis_dvd_of_ge_N {p N x1 x2 x3 a1 a2 a3 b1 b2 b3 : Nat}
    (hN : IsPPowerLike p N) (ha1 : a1 < N) (ha2 : a2 < N) (hb1 : b1 < N) (hb2 : b2 < N)
    (hge : N ≤ x1 ∨ N ≤ x2) :
    p ∣ natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 := by
  unfold natHeis
  by_cases hlc : a3 + b3 ≤ x3
  · rw [if_pos hlc]; dsimp only
    let k3 := x3 - a3 - b3
    by_cases hcond : k3 ≤ a1 ∧ k3 ≤ b2 ∧ (a1 - k3) + b1 = x1 ∧ a2 + (b2 - k3) = x2
    · rw [if_pos hcond]
      obtain ⟨h1, h2, h3, h4⟩ := hcond
      cases hge with
      | inl hx1 =>
        have hdvd : p ∣ natBinom x1 (a1 - k3) :=
          natBinom_dvd_of_ge_N hN hx1 (by omega) (by omega)
        exact Nat.dvd_trans hdvd (Nat.dvd_trans (Nat.dvd_mul_right _ _)
          (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)))
      | inr hx2 =>
        have hdvd : p ∣ natBinom x2 a2 :=
          natBinom_dvd_of_ge_N hN hx2 ha2 (by omega)
        have h12 : p ∣ natBinom x1 (a1 - k3) * natBinom x2 a2 :=
          Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)
        exact Nat.dvd_trans h12 (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    · rw [if_neg hcond]; exact Nat.dvd_zero p
  · rw [if_neg hlc]; exact Nat.dvd_zero p

private theorem natSum_trunc_mod {p N B : Nat} (hNB : N ≤ B) (f : Nat → Nat)
    (hdvd : ∀ x, N ≤ x → x < B → p ∣ f x) :
    natSum N f % p = natSum B f % p := by
  have heq : B = N + (B - N) := (Nat.add_sub_of_le hNB).symm
  rw [heq, natSum_split, Nat.add_mod]
  have htail : p ∣ natSum (B - N) (fun j => f (N + j)) := by
    apply natSum_dvd
    intro j hj
    exact hdvd (N + j) (Nat.le_add_right N j) (by omega)
  rw [Nat.dvd_iff_mod_eq_zero.mp htail, Nat.add_zero, Nat.mod_mod]

private theorem fpSum_triple_ofNat {p N : Nat} (hp : 0 < p) (hN : 0 < N)
    (f : Nat → Nat → Nat → Nat) :
    fpSum hp (fun x : Fin (N * N * N) =>
      fpOfNat hp (f (monI x).val (monJ hN x).val (monK hN x).val)) =
    fpOfNat hp (natSum N (fun x1 => natSum N (fun x2 => natSum N (fun x3 => f x1 x2 x3)))) := by
  rw [fpSum_pair hp]
  have h1 : ∀ ij : Fin (N * N),
      fpSum hp (fun k : Fin N =>
        fpOfNat hp (f (monI (pairIdx ij k)).val (monJ hN (pairIdx ij k)).val (monK hN (pairIdx ij k)).val)) =
      fpOfNat hp (natSum N (fun x3 => f (pairFst ij).val (pairSnd hN ij).val x3)) := by
    intro ij
    rw [fpSum_eq_fpOfNat_natSum hp]
    apply Fin.ext; simp only [fpOfNat_val]
    apply natSum_mod_congr
    intro x3 hx3
    rw [dif_pos hx3]
    show (f (monI (pairIdx ij ⟨x3, hx3⟩)).val (monJ hN (pairIdx ij ⟨x3, hx3⟩)).val
            (monK hN (pairIdx ij ⟨x3, hx3⟩)).val) % p % p = _
    unfold monI monJ monK
    rw [pairFst_pairIdx, pairSnd_pairIdx hN, Nat.mod_mod]
  rw [fpSum_congr hp h1, fpSum_pair hp]
  have h2 : ∀ i : Fin N,
      fpSum hp (fun j : Fin N =>
        fpOfNat hp (natSum N (fun x3 => f (pairFst (pairIdx i j)).val (pairSnd hN (pairIdx i j)).val x3))) =
      fpOfNat hp (natSum N (fun x2 => natSum N (fun x3 => f i.val x2 x3))) := by
    intro i
    rw [fpSum_eq_fpOfNat_natSum hp]
    apply Fin.ext; simp only [fpOfNat_val]
    apply natSum_mod_congr
    intro x2 hx2
    rw [dif_pos hx2, pairFst_pairIdx, pairSnd_pairIdx hN, Nat.mod_mod]
  rw [fpSum_congr hp h2, fpSum_eq_fpOfNat_natSum hp]
  apply Fin.ext; simp only [fpOfNat_val]
  apply natSum_mod_congr
  intro x1 hx1
  rw [dif_pos hx1, Nat.mod_mod]

private theorem heisenbergCoalg_isCoalg {p N : Nat} (hp : 1 < p) (hN : 0 < N)
    (hpow : IsPPowerLike p N) : IsCoalg hp (heisenbergCoalg p N hp hN) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  unfold IsCoalg heisenbergCoalg; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- eps unitIdx = 1
    show (if monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ then fpOne hp else fpZero hp0) = fpOne hp
    exact if_pos rfl
  · -- delta unitIdx a b
    intro a b
    show heisDeltaCoeff p N hp0 hN (monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩) a b = _
    rw [heisDeltaCoeff_eq_natHeis, monI_monIdx, monJ_monIdx, monK_monIdx]
    by_cases hab : a = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ ∧ b = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩
    · rw [if_pos hab, hab.1, hab.2, monI_monIdx, monJ_monIdx, monK_monIdx]
      unfold natHeis; simp [natBinom, fpOfNat_one hp]
    · rw [if_neg hab]
      unfold natHeis
      by_cases hlc : (monK hN a).val + (monK hN b).val ≤ 0
      · rw [if_pos hlc]; dsimp only
        have hneg : ¬ (0 - (monK hN a).val - (monK hN b).val ≤ (monI a).val ∧
            0 - (monK hN a).val - (monK hN b).val ≤ (monJ hN b).val ∧
            (monI a).val - (0 - (monK hN a).val - (monK hN b).val) + (monI b).val = 0 ∧
            (monJ hN a).val + ((monJ hN b).val - (0 - (monK hN a).val - (monK hN b).val)) = 0) := by
          intro hcond
          apply hab
          constructor
          · rw [← monIdx_eta hN a]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
          · rw [← monIdx_eta hN b]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
        rw [if_neg hneg, fpOfNat_zero]
      · rw [if_neg hlc, fpOfNat_zero]
  · -- coassoc
    intro m a b c
    show fpSum hp0 (fun x => fpMul (heisDeltaCoeff p N hp0 hN m x c) (heisDeltaCoeff p N hp0 hN x a b)) =
         fpSum hp0 (fun y => fpMul (heisDeltaCoeff p N hp0 hN m a y) (heisDeltaCoeff p N hp0 hN y b c))
    have hL1 : fpSum hp0 (fun x => fpMul (heisDeltaCoeff p N hp0 hN m x c) (heisDeltaCoeff p N hp0 hN x a b)) =
        fpOfNat hp0 (natHeisLHS N (monI m).val (monJ hN m).val (monK hN m).val
          (monI a).val (monJ hN a).val (monK hN a).val
          (monI b).val (monJ hN b).val (monK hN b).val
          (monI c).val (monJ hN c).val (monK hN c).val) := by
      have hcongr : ∀ x, fpMul (heisDeltaCoeff p N hp0 hN m x c) (heisDeltaCoeff p N hp0 hN x a b) =
          fpOfNat hp0 (natHeis (monI m).val (monJ hN m).val (monK hN m).val (monI x).val (monJ hN x).val (monK hN x).val (monI c).val (monJ hN c).val (monK hN c).val *
                       natHeis (monI x).val (monJ hN x).val (monK hN x).val (monI a).val (monJ hN a).val (monK hN a).val (monI b).val (monJ hN b).val (monK hN b).val) := by
        intro x; rw [heisDeltaCoeff_eq_natHeis, heisDeltaCoeff_eq_natHeis, ← fpOfNat_mul]
      rw [fpSum_congr hp0 hcongr]; exact fpSum_triple_ofNat hp0 hN (fun x1 x2 x3 => natHeis (monI m).val (monJ hN m).val (monK hN m).val x1 x2 x3 (monI c).val (monJ hN c).val (monK hN c).val * natHeis x1 x2 x3 (monI a).val (monJ hN a).val (monK hN a).val (monI b).val (monJ hN b).val (monK hN b).val)
    have hR1 : fpSum hp0 (fun y => fpMul (heisDeltaCoeff p N hp0 hN m a y) (heisDeltaCoeff p N hp0 hN y b c)) =
        fpOfNat hp0 (natHeisRHS N (monI m).val (monJ hN m).val (monK hN m).val
          (monI a).val (monJ hN a).val (monK hN a).val
          (monI b).val (monJ hN b).val (monK hN b).val
          (monI c).val (monJ hN c).val (monK hN c).val) := by
      have hcongr : ∀ y, fpMul (heisDeltaCoeff p N hp0 hN m a y) (heisDeltaCoeff p N hp0 hN y b c) =
          fpOfNat hp0 (natHeis (monI m).val (monJ hN m).val (monK hN m).val (monI a).val (monJ hN a).val (monK hN a).val (monI y).val (monJ hN y).val (monK hN y).val *
                       natHeis (monI y).val (monJ hN y).val (monK hN y).val (monI b).val (monJ hN b).val (monK hN b).val (monI c).val (monJ hN c).val (monK hN c).val) := by
        intro y; rw [heisDeltaCoeff_eq_natHeis, heisDeltaCoeff_eq_natHeis, ← fpOfNat_mul]
      rw [fpSum_congr hp0 hcongr]; exact fpSum_triple_ofNat hp0 hN (fun y1 y2 y3 => natHeis (monI m).val (monJ hN m).val (monK hN m).val (monI a).val (monJ hN a).val (monK hN a).val y1 y2 y3 * natHeis y1 y2 y3 (monI b).val (monJ hN b).val (monK hN b).val (monI c).val (monJ hN c).val (monK hN c).val)
    rw [hL1, hR1]
    apply Fin.ext; simp only [fpOfNat_val]
    let B := 2 * N + 2
    have hNB : N ≤ B := by omega
    have hco := natHeis_coassoc (B := B) (monI m).val (monJ hN m).val (monK hN m).val
      (monI a).val (monJ hN a).val (monK hN a).val
      (monI b).val (monJ hN b).val (monK hN b).val
      (monI c).val (monJ hN c).val (monK hN c).val
      (by have := (monI a).isLt; have := (monI b).isLt; omega)
      (by have := (monJ hN a).isLt; have := (monJ hN b).isLt; omega)
      (by have := (monI b).isLt; have := (monI c).isLt; omega)
      (by have := (monJ hN b).isLt; have := (monJ hN c).isLt; omega)
      (by have := (monK hN m).isLt; omega)
    have hLmod : natHeisLHS N (monI m).val (monJ hN m).val (monK hN m).val
        (monI a).val (monJ hN a).val (monK hN a).val
        (monI b).val (monJ hN b).val (monK hN b).val
        (monI c).val (monJ hN c).val (monK hN c).val % p =
      natHeisLHS B (monI m).val (monJ hN m).val (monK hN m).val
        (monI a).val (monJ hN a).val (monK hN a).val
        (monI b).val (monJ hN b).val (monK hN b).val
        (monI c).val (monJ hN c).val (monK hN c).val % p := by
      unfold natHeisLHS
      have hstep1 :
          natSum N (fun x1 => natSum N (fun x2 => natSum N (fun x3 =>
            natHeis (monI m).val (monJ hN m).val (monK hN m).val x1 x2 x3 (monI c).val (monJ hN c).val (monK hN c).val *
            natHeis x1 x2 x3 (monI a).val (monJ hN a).val (monK hN a).val (monI b).val (monJ hN b).val (monK hN b).val))) % p =
          natSum N (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
            natHeis (monI m).val (monJ hN m).val (monK hN m).val x1 x2 x3 (monI c).val (monJ hN c).val (monK hN c).val *
            natHeis x1 x2 x3 (monI a).val (monJ hN a).val (monK hN a).val (monI b).val (monJ hN b).val (monK hN b).val))) % p := by
        apply natSum_mod_congr; intro x1 _
        have hstep2 :
            natSum N (fun x2 => natSum N (fun x3 =>
              natHeis (monI m).val (monJ hN m).val (monK hN m).val x1 x2 x3 (monI c).val (monJ hN c).val (monK hN c).val *
              natHeis x1 x2 x3 (monI a).val (monJ hN a).val (monK hN a).val (monI b).val (monJ hN b).val (monK hN b).val)) % p =
            natSum N (fun x2 => natSum B (fun x3 =>
              natHeis (monI m).val (monJ hN m).val (monK hN m).val x1 x2 x3 (monI c).val (monJ hN c).val (monK hN c).val *
              natHeis x1 x2 x3 (monI a).val (monJ hN a).val (monK hN a).val (monI b).val (monJ hN b).val (monK hN b).val)) % p := by
          apply natSum_mod_congr; intro x2 _
          apply natSum_trunc_mod hNB
          intro x3 hx3 _
          have h0 : natHeis (monI m).val (monJ hN m).val (monK hN m).val x1 x2 x3 (monI c).val (monJ hN c).val (monK hN c).val = 0 :=
            natHeis_eq_zero_of_gt_x3 (by have := (monK hN m).isLt; omega)
          rw [h0, Nat.zero_mul]; exact Nat.dvd_zero p
        rw [hstep2]
        apply natSum_trunc_mod hNB
        intro x2 hx2 _
        apply natSum_dvd; intro x3 _
        exact Nat.dvd_trans (natHeis_dvd_of_ge_N hpow (monI a).isLt (monJ hN a).isLt (monI b).isLt (monJ hN b).isLt (Or.inr hx2))
          (Nat.dvd_mul_left _ _)
      rw [hstep1]
      apply natSum_trunc_mod hNB
      intro x1 hx1 _
      apply natSum_dvd; intro x2 _; apply natSum_dvd; intro x3 _
      exact Nat.dvd_trans (natHeis_dvd_of_ge_N hpow (monI a).isLt (monJ hN a).isLt (monI b).isLt (monJ hN b).isLt (Or.inl hx1))
        (Nat.dvd_mul_left _ _)
    have hRmod : natHeisRHS N (monI m).val (monJ hN m).val (monK hN m).val
        (monI a).val (monJ hN a).val (monK hN a).val
        (monI b).val (monJ hN b).val (monK hN b).val
        (monI c).val (monJ hN c).val (monK hN c).val % p =
      natHeisRHS B (monI m).val (monJ hN m).val (monK hN m).val
        (monI a).val (monJ hN a).val (monK hN a).val
        (monI b).val (monJ hN b).val (monK hN b).val
        (monI c).val (monJ hN c).val (monK hN c).val % p := by
      unfold natHeisRHS
      have hstep1 :
          natSum N (fun y1 => natSum N (fun y2 => natSum N (fun y3 =>
            natHeis (monI m).val (monJ hN m).val (monK hN m).val (monI a).val (monJ hN a).val (monK hN a).val y1 y2 y3 *
            natHeis y1 y2 y3 (monI b).val (monJ hN b).val (monK hN b).val (monI c).val (monJ hN c).val (monK hN c).val))) % p =
          natSum N (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
            natHeis (monI m).val (monJ hN m).val (monK hN m).val (monI a).val (monJ hN a).val (monK hN a).val y1 y2 y3 *
            natHeis y1 y2 y3 (monI b).val (monJ hN b).val (monK hN b).val (monI c).val (monJ hN c).val (monK hN c).val))) % p := by
        apply natSum_mod_congr; intro y1 _
        have hstep2 :
            natSum N (fun y2 => natSum N (fun y3 =>
              natHeis (monI m).val (monJ hN m).val (monK hN m).val (monI a).val (monJ hN a).val (monK hN a).val y1 y2 y3 *
              natHeis y1 y2 y3 (monI b).val (monJ hN b).val (monK hN b).val (monI c).val (monJ hN c).val (monK hN c).val)) % p =
            natSum N (fun y2 => natSum B (fun y3 =>
              natHeis (monI m).val (monJ hN m).val (monK hN m).val (monI a).val (monJ hN a).val (monK hN a).val y1 y2 y3 *
              natHeis y1 y2 y3 (monI b).val (monJ hN b).val (monK hN b).val (monI c).val (monJ hN c).val (monK hN c).val)) % p := by
          apply natSum_mod_congr; intro y2 _
          apply natSum_trunc_mod hNB
          intro y3 hy3 _
          have h0 : natHeis (monI m).val (monJ hN m).val (monK hN m).val (monI a).val (monJ hN a).val (monK hN a).val y1 y2 y3 = 0 :=
            natHeis_eq_zero_of_gt_x3 (by have := (monK hN m).isLt; omega)
          rw [h0, Nat.zero_mul]; exact Nat.dvd_zero p
        rw [hstep2]
        apply natSum_trunc_mod hNB
        intro y2 hy2 _
        apply natSum_dvd; intro y3 _
        exact Nat.dvd_trans (natHeis_dvd_of_ge_N hpow (monI b).isLt (monJ hN b).isLt (monI c).isLt (monJ hN c).isLt (Or.inr hy2))
          (Nat.dvd_mul_left _ _)
      rw [hstep1]
      apply natSum_trunc_mod hNB
      intro y1 hy1 _
      apply natSum_dvd; intro y2 _; apply natSum_dvd; intro y3 _
      exact Nat.dvd_trans (natHeis_dvd_of_ge_N hpow (monI b).isLt (monJ hN b).isLt (monI c).isLt (monJ hN c).isLt (Or.inl hy1))
        (Nat.dvd_mul_left _ _)
    rw [hLmod, hRmod, hco]
  · -- counit_left
    intro m b
    let u := monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩
    have hsum : fpSum hp0 (fun a => fpMul (if a = u then fpOne hp else fpZero hp0) (heisDeltaCoeff p N hp0 hN m a b)) =
        heisDeltaCoeff p N hp0 hN m u b := by
      rw [fpSum_single hp0 u _ (fun a ha => by rw [if_neg ha, fpZero_mul]), if_pos rfl, fpOne_mul]
    show fpSum hp0 (fun a => fpMul (if a = u then fpOne hp else fpZero hp0) (heisDeltaCoeff p N hp0 hN m a b)) = _
    rw [hsum, heisDeltaCoeff_eq_natHeis, monI_monIdx, monJ_monIdx, monK_monIdx]
    by_cases hmb : m = b
    · rw [if_pos hmb, hmb]
      unfold natHeis
      rw [if_pos (by simp)]; dsimp only
      rw [if_pos (by simp)]
      simp [natBinom, natBinom_self, fpOfNat_one hp]
    · rw [if_neg hmb]
      unfold natHeis
      by_cases hle : 0 + (monK hN b).val ≤ (monK hN m).val
      · rw [if_pos hle]; dsimp only
        have hneg : ¬ ((monK hN m).val - 0 - (monK hN b).val ≤ 0 ∧
            (monK hN m).val - 0 - (monK hN b).val ≤ (monJ hN b).val ∧
            0 - ((monK hN m).val - 0 - (monK hN b).val) + (monI b).val = (monI m).val ∧
            0 + ((monJ hN b).val - ((monK hN m).val - 0 - (monK hN b).val)) = (monJ hN m).val) := by
          intro hcond; apply hmb
          rw [← monIdx_eta hN m, ← monIdx_eta hN b]
          congr 1 <;> apply Fin.ext <;> omega
        rw [if_neg hneg, fpOfNat_zero]
      · rw [if_neg hle, fpOfNat_zero]
  · -- counit_right
    intro m a
    let u := monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩
    have hsum : fpSum hp0 (fun b => fpMul (heisDeltaCoeff p N hp0 hN m a b) (if b = u then fpOne hp else fpZero hp0)) =
        heisDeltaCoeff p N hp0 hN m a u := by
      rw [fpSum_single hp0 u _ (fun b hb => by rw [if_neg hb, fpMul_zero]), if_pos rfl, fpMul_one]
    show fpSum hp0 (fun b => fpMul (heisDeltaCoeff p N hp0 hN m a b) (if b = u then fpOne hp else fpZero hp0)) = _
    rw [hsum, heisDeltaCoeff_eq_natHeis, monI_monIdx, monJ_monIdx, monK_monIdx]
    by_cases hma : m = a
    · rw [if_pos hma, hma]
      unfold natHeis
      rw [if_pos (by simp)]; dsimp only
      rw [if_pos (by simp)]
      simp [natBinom_self, fpOfNat_one hp]
    · rw [if_neg hma]
      unfold natHeis
      by_cases hle : (monK hN a).val + 0 ≤ (monK hN m).val
      · rw [if_pos hle]; dsimp only
        have hneg : ¬ ((monK hN m).val - (monK hN a).val - 0 ≤ (monI a).val ∧
            (monK hN m).val - (monK hN a).val - 0 ≤ 0 ∧
            (monI a).val - ((monK hN m).val - (monK hN a).val - 0) + 0 = (monI m).val ∧
            (monJ hN a).val + (0 - ((monK hN m).val - (monK hN a).val - 0)) = (monJ hN m).val) := by
          intro hcond; apply hma
          rw [← monIdx_eta hN m, ← monIdx_eta hN a]
          congr 1 <;> apply Fin.ext <;> omega
        rw [if_neg hneg, fpOfNat_zero]
      · rw [if_neg hle, fpOfNat_zero]

/-! General `redDelta` simplification for coalgebras with `eps = δ_{unitIdx}` -/

private def HasStdEps {p : Nat} (hp : 1 < p) (C : RawCoalg p) : Prop :=
  ∀ m, C.eps m = if m = C.unitIdx then fpOne hp else fpZero (Nat.lt_trans Nat.zero_lt_one hp)

private theorem redDelta_std {p : Nat} {hp : 1 < p} {C : RawCoalg p}
    (hC : IsCoalg hp C) (heps : HasStdEps hp C) (m a b : Fin C.dim) :
    redDelta hp C m a b =
    if a = C.unitIdx ∨ b = C.unitIdx then fpZero (Nat.lt_trans Nat.zero_lt_one hp) else C.delta m a b := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  unfold redDelta; dsimp only
  have hL : ∀ b', C.delta m C.unitIdx b' = if m = b' then fpOne hp else fpZero hp0 := by
    intro b'
    have h := hC.2.2.2.1 m b'
    rw [fpSum_single hp0 C.unitIdx _ (fun x hx => by rw [heps x, if_neg hx, fpZero_mul]),
        heps C.unitIdx, if_pos rfl, fpOne_mul] at h
    exact h
  have hR : ∀ a', C.delta m a' C.unitIdx = if m = a' then fpOne hp else fpZero hp0 := by
    intro a'
    have h := hC.2.2.2.2 m a'
    rw [fpSum_single hp0 C.unitIdx _ (fun x hx => by rw [heps x, if_neg hx, fpMul_zero]),
        heps C.unitIdx, if_pos rfl, fpMul_one] at h
    exact h
  by_cases ha : a = C.unitIdx
  · subst ha
    rw [if_pos (Or.inl rfl), hL b]
    by_cases hb : b = C.unitIdx
    · subst hb
      rw [heps m]
      by_cases hm : m = C.unitIdx
      · subst hm
        simp only [↓reduceIte, and_self]; rw [fpSub_self hp0, fpZero_sub hp0, fpNeg_add hp0]
      · have hne : C.unitIdx ≠ m := Ne.symm hm
        simp only [if_neg hm, if_neg hne, ↓reduceIte, and_true, true_and]; rw [fpSub_zero hp0, fpSub_zero hp0, fpAdd_zero hp0]
    · rw [if_neg (fun h : C.unitIdx = m ∧ b = C.unitIdx => hb h.2),
          if_neg (fun h : C.unitIdx = C.unitIdx ∧ b = C.unitIdx => hb h.2),
          fpSub_zero, fpAdd_zero]
      by_cases hmb : m = b
      · subst hmb; simp only [↓reduceIte, and_self]; exact fpSub_self hp0 _
      · rw [if_neg hmb, if_neg (fun h : C.unitIdx = C.unitIdx ∧ b = m => hmb h.2.symm), fpSub_zero]
  · by_cases hb : b = C.unitIdx
    · subst hb
      rw [if_pos (Or.inr rfl), hR a,
          if_neg (fun h : a = C.unitIdx ∧ C.unitIdx = m => ha h.1),
          if_neg (fun h : a = C.unitIdx ∧ C.unitIdx = C.unitIdx => ha h.1),
          fpSub_zero, fpAdd_zero]
      by_cases hma : m = a
      · subst hma; simp only [↓reduceIte, and_self]; exact fpSub_self hp0 _
      · rw [if_neg hma, if_neg (fun h : a = m ∧ C.unitIdx = C.unitIdx => hma h.1.symm), fpSub_zero]
    · rw [if_neg (fun h : a = C.unitIdx ∨ b = C.unitIdx => h.elim ha hb),
          if_neg (fun h : a = m ∧ b = C.unitIdx => hb h.2),
          if_neg (fun h : a = C.unitIdx ∧ b = m => ha h.1),
          if_neg (fun h : a = C.unitIdx ∧ b = C.unitIdx => ha h.1),
          fpSub_zero, fpSub_zero, fpAdd_zero]

private theorem inAug_std_iff {p : Nat} {hp : 1 < p} {C : RawCoalg p}
    (heps : HasStdEps hp C) (v : Fin C.dim → Fin p) :
    InAug (Nat.lt_trans Nat.zero_lt_one hp) C v ↔
    v C.unitIdx = fpZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  unfold InAug
  rw [fpSum_single hp0 C.unitIdx _ (fun m hm => by rw [heps m, if_neg hm, fpMul_zero]),
      heps C.unitIdx, if_pos rfl, fpMul_one]

private theorem inAug2_std_iff {p : Nat} {hp : 1 < p} {C : RawCoalg p}
    (heps : HasStdEps hp C) (w : Fin C.dim → Fin C.dim → Fin p) :
    InAug2 (Nat.lt_trans Nat.zero_lt_one hp) C w ↔
    (∀ b, w C.unitIdx b = fpZero (Nat.lt_trans Nat.zero_lt_one hp)) ∧
    (∀ a, w a C.unitIdx = fpZero (Nat.lt_trans Nat.zero_lt_one hp)) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  unfold InAug2
  constructor <;> intro ⟨h1, h2⟩ <;> constructor
  · intro b; have hb := h1 b
    rw [fpSum_single hp0 C.unitIdx _ (fun m hm => by rw [heps m, if_neg hm, fpMul_zero]),
        heps C.unitIdx, if_pos rfl, fpMul_one] at hb; exact hb
  · intro a; have ha := h2 a
    rw [fpSum_single hp0 C.unitIdx _ (fun m hm => by rw [heps m, if_neg hm, fpMul_zero]),
        heps C.unitIdx, if_pos rfl, fpMul_one] at ha; exact ha
  · intro b
    rw [fpSum_single hp0 C.unitIdx _ (fun m hm => by rw [heps m, if_neg hm, fpMul_zero]),
        heps C.unitIdx, if_pos rfl, fpMul_one]; exact h1 b
  · intro a
    rw [fpSum_single hp0 C.unitIdx _ (fun m hm => by rw [heps m, if_neg hm, fpMul_zero]),
        heps C.unitIdx, if_pos rfl, fpMul_one]; exact h2 a

/-! `Ext¹` dimensions for `H*(p)`, `B*(p)`, and `C ⊗ D` -/

private theorem heisenbergCoalg_hasStdEps {p N : Nat} (hp : 1 < p) (hN : 0 < N) :
    HasStdEps hp (heisenbergCoalg p N hp hN) := fun _ => rfl

private theorem redDelta_heis_eq {p N : Nat} (hp : 1 < p) (hN : 0 < N) (hpow : IsPPowerLike p N)
    (m a b : Fin (heisenbergCoalg p N hp hN).dim) :
    redDelta hp (heisenbergCoalg p N hp hN) m a b =
    if a = (heisenbergCoalg p N hp hN).unitIdx ∨ b = (heisenbergCoalg p N hp hN).unitIdx
    then fpZero (Nat.lt_trans Nat.zero_lt_one hp)
    else heisDeltaCoeff p N (Nat.lt_trans Nat.zero_lt_one hp) hN m a b :=
  redDelta_std (heisenbergCoalg_isCoalg hp hN hpow) (heisenbergCoalg_hasStdEps hp hN) m a b

private theorem redDelta_heis_nat {p N : Nat} (hp : 1 < p) (hN : 0 < N) (hpow : IsPPowerLike p N)
    (m a b : Fin (heisenbergCoalg p N hp hN).dim) :
    redDelta hp (heisenbergCoalg p N hp hN) m a b =
    if a = (heisenbergCoalg p N hp hN).unitIdx ∨ b = (heisenbergCoalg p N hp hN).unitIdx
    then fpZero (Nat.lt_trans Nat.zero_lt_one hp)
    else fpOfNat (Nat.lt_trans Nat.zero_lt_one hp)
      (natHeis (monI m).val (monJ hN m).val (monK hN m).val
               (monI a).val (monJ hN a).val (monK hN a).val
               (monI b).val (monJ hN b).val (monK hN b).val) := by
  rw [redDelta_heis_eq hp hN hpow]
  split
  · rfl
  · exact heisDeltaCoeff_eq_natHeis p N (Nat.lt_trans Nat.zero_lt_one hp) hN m a b

private theorem monIdx_ne_unit_of_i {N : Nat} {hN : 0 < N} {i j k : Fin N} (hi : 0 < i.val) :
    monIdx i j k ≠ monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ := by
  intro h; have := (monIdx_inj h).1; have := congrArg Fin.val this; dsimp only at this; omega

private theorem monIdx_ne_unit_of_j {N : Nat} {hN : 0 < N} {i j k : Fin N} (hj : 0 < j.val) :
    monIdx i j k ≠ monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ := by
  intro h; have := (monIdx_inj h).2.1; have := congrArg Fin.val this; dsimp only at this; omega

private theorem monIdx_ne_unit_of_k {N : Nat} {hN : 0 < N} {i j k : Fin N} (hk : 0 < k.val) :
    monIdx i j k ≠ monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ := by
  intro h; have := (monIdx_inj h).2.2; have := congrArg Fin.val this; dsimp only at this; omega

private theorem fpSum_two {p : Nat} (hp : 0 < p) (f : Fin 2 → Fin p) :
    fpSum hp f = fpAdd (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := by
  simp only [fpSum, fpAdd_zero]; rfl

private theorem fpSum_four {p : Nat} (hp : 0 < p) (f : Fin 4 → Fin p) :
    fpSum hp f = fpAdd (f ⟨0, by decide⟩)
      (fpAdd (f ⟨1, by decide⟩) (fpAdd (f ⟨2, by decide⟩) (f ⟨3, by decide⟩))) := by
  simp only [fpSum, fpAdd_zero]; rfl

private def basisVec {p : Nat} (hp : 1 < p) (C : RawCoalg p) (target : Fin C.dim) : Fin C.dim → Fin p :=
  fun m => if m = target then fpOne hp else fpZero (Nat.lt_trans Nat.zero_lt_one hp)

private theorem heis_basis_prim_x {p N : Nat} (hp : 1 < p) (hN : 0 < N) (hpow : IsPPowerLike p N)
    (r : Fin N) (hr : 0 < r.val) (hdvd : ∀ t, 0 < t → t < r.val → p ∣ natBinom r.val t) :
    IsPrim hp (heisenbergCoalg p N hp hN)
      (basisVec hp (heisenbergCoalg p N hp hN) (monIdx r ⟨0, hN⟩ ⟨0, hN⟩)) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  let C := heisenbergCoalg p N hp hN
  let target : Fin C.dim := monIdx r ⟨0, hN⟩ ⟨0, hN⟩
  refine ⟨?_, ?_⟩
  · rw [inAug_std_iff (heisenbergCoalg_hasStdEps hp hN)]
    unfold basisVec
    exact if_neg (Ne.symm (monIdx_ne_unit_of_i hr))
  · intro a b
    unfold cobarD1 basisVec
    rw [fpSum_single hp0 target _ (fun m hm => by rw [if_neg hm, fpZero_mul]), if_pos rfl, fpOne_mul]
    rw [redDelta_heis_nat hp hN hpow]
    split
    · rfl
    · next hne =>
      rw [monI_monIdx, monJ_monIdx, monK_monIdx]
      unfold natHeis
      by_cases hlc : (monK hN a).val + (monK hN b).val ≤ 0
      · rw [if_pos hlc]; dsimp only
        by_cases hcond : 0 - (monK hN a).val - (monK hN b).val ≤ (monI a).val ∧
            0 - (monK hN a).val - (monK hN b).val ≤ (monJ hN b).val ∧
            (monI a).val - (0 - (monK hN a).val - (monK hN b).val) + (monI b).val = r.val ∧
            (monJ hN a).val + ((monJ hN b).val - (0 - (monK hN a).val - (monK hN b).val)) = 0
        · rw [if_pos hcond]
          have ha_pos : 0 < (monI a).val := by
            by_cases h0 : (monI a).val = 0
            · exfalso; apply hne; left
              change a = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩
              rw [← monIdx_eta hN a]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · omega
          have ha_lt : (monI a).val < r.val := by
            by_cases h0 : (monI b).val = 0
            · exfalso; apply hne; right
              change b = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩
              rw [← monIdx_eta hN b]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · omega
          apply fpOfNat_eq_zero_of_dvd hp0
          have hsub : (monI a).val - (0 - (monK hN a).val - (monK hN b).val) = (monI a).val := by omega
          rw [hsub]
          exact Nat.dvd_trans (hdvd (monI a).val ha_pos ha_lt)
            (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)))
        · rw [if_neg hcond, fpOfNat_zero]
      · rw [if_neg hlc, fpOfNat_zero]

private theorem heis_basis_prim_y {p N : Nat} (hp : 1 < p) (hN : 0 < N) (hpow : IsPPowerLike p N)
    (r : Fin N) (hr : 0 < r.val) (hdvd : ∀ t, 0 < t → t < r.val → p ∣ natBinom r.val t) :
    IsPrim hp (heisenbergCoalg p N hp hN)
      (basisVec hp (heisenbergCoalg p N hp hN) (monIdx ⟨0, hN⟩ r ⟨0, hN⟩)) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  let C := heisenbergCoalg p N hp hN
  let target : Fin C.dim := monIdx ⟨0, hN⟩ r ⟨0, hN⟩
  refine ⟨?_, ?_⟩
  · rw [inAug_std_iff (heisenbergCoalg_hasStdEps hp hN)]
    unfold basisVec
    exact if_neg (Ne.symm (monIdx_ne_unit_of_j hr))
  · intro a b
    unfold cobarD1 basisVec
    rw [fpSum_single hp0 target _ (fun m hm => by rw [if_neg hm, fpZero_mul]), if_pos rfl, fpOne_mul]
    rw [redDelta_heis_nat hp hN hpow]
    split
    · rfl
    · next hne =>
      rw [monI_monIdx, monJ_monIdx, monK_monIdx]
      unfold natHeis
      by_cases hlc : (monK hN a).val + (monK hN b).val ≤ 0
      · rw [if_pos hlc]; dsimp only
        by_cases hcond : 0 - (monK hN a).val - (monK hN b).val ≤ (monI a).val ∧
            0 - (monK hN a).val - (monK hN b).val ≤ (monJ hN b).val ∧
            (monI a).val - (0 - (monK hN a).val - (monK hN b).val) + (monI b).val = 0 ∧
            (monJ hN a).val + ((monJ hN b).val - (0 - (monK hN a).val - (monK hN b).val)) = r.val
        · rw [if_pos hcond]
          have hb_pos : 0 < (monJ hN a).val := by
            by_cases h0 : (monJ hN a).val = 0
            · exfalso; apply hne; left
              change a = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩
              rw [← monIdx_eta hN a]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · omega
          have hb_lt : (monJ hN a).val < r.val := by
            by_cases h0 : (monJ hN b).val = 0
            · exfalso; apply hne; right
              change b = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩
              rw [← monIdx_eta hN b]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · omega
          apply fpOfNat_eq_zero_of_dvd hp0
          have h1 : p ∣ natBinom 0 ((monI a).val - (0 - (monK hN a).val - (monK hN b).val)) * natBinom r.val (monJ hN a).val :=
            Nat.dvd_trans (hdvd (monJ hN a).val hb_pos hb_lt) (Nat.dvd_mul_left _ _)
          exact Nat.dvd_trans h1 (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
        · rw [if_neg hcond, fpOfNat_zero]
      · rw [if_neg hlc, fpOfNat_zero]

/-- Key vanishing helper: if `la = 0` or `rb = 0`, `heisDeltaCoeff m a b` is nonzero for a UNIQUE `m`. -/
private theorem cobarD1_heis_k3_zero {p N : Nat} (hp : 1 < p) (hN : 0 < N) (hpow : IsPPowerLike p N)
    (v : Fin (heisenbergCoalg p N hp hN).dim → Fin p)
    (a b : Fin (heisenbergCoalg p N hp hN).dim)
    (ha : a ≠ (heisenbergCoalg p N hp hN).unitIdx)
    (hb : b ≠ (heisenbergCoalg p N hp hN).unitIdx)
    (hk3 : (monI a).val = 0 ∨ (monJ hN b).val = 0)
    (hi : (monI a).val + (monI b).val < N)
    (hj : (monJ hN a).val + (monJ hN b).val < N)
    (hk : (monK hN a).val + (monK hN b).val < N) :
    cobarD1 hp (heisenbergCoalg p N hp hN) v a b =
    fpMul (v (monIdx ⟨(monI a).val + (monI b).val, hi⟩
                     ⟨(monJ hN a).val + (monJ hN b).val, hj⟩
                     ⟨(monK hN a).val + (monK hN b).val, hk⟩))
          (fpOfNat (Nat.lt_trans Nat.zero_lt_one hp)
            (natBinom ((monI a).val + (monI b).val) (monI a).val *
             natBinom ((monJ hN a).val + (monJ hN b).val) (monJ hN a).val *
             natBinom ((monK hN a).val + (monK hN b).val) (monK hN a).val)) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  let C := heisenbergCoalg p N hp hN
  let target : Fin C.dim :=
    monIdx ⟨(monI a).val + (monI b).val, hi⟩
           ⟨(monJ hN a).val + (monJ hN b).val, hj⟩
           ⟨(monK hN a).val + (monK hN b).val, hk⟩
  unfold cobarD1
  rw [fpSum_single hp0 target]
  · rw [redDelta_heis_nat hp hN hpow, if_neg (fun h => h.elim ha hb),
        monI_monIdx, monJ_monIdx, monK_monIdx]
    unfold natHeis; dsimp only
    rw [if_pos (Nat.le_refl _)]
    have hsub0 : (monK hN a).val + (monK hN b).val - (monK hN a).val - (monK hN b).val = 0 := by omega
    rw [hsub0, if_pos (by omega)]
    have hsub1 : (monK hN a).val + (monK hN b).val - (monK hN a).val = (monK hN b).val := by omega
    rw [hsub1, Nat.sub_zero, natBinom_self, Nat.mul_one]
  · intro m hm
    rw [redDelta_heis_nat hp hN hpow, if_neg (fun h => h.elim ha hb)]
    unfold natHeis
    by_cases hlc : (monK hN a).val + (monK hN b).val ≤ (monK hN m).val
    · rw [if_pos hlc]
      have hneg : ¬ ((monK hN m).val - (monK hN a).val - (monK hN b).val ≤ (monI a).val ∧
          (monK hN m).val - (monK hN a).val - (monK hN b).val ≤ (monJ hN b).val ∧
          (monI a).val - ((monK hN m).val - (monK hN a).val - (monK hN b).val) + (monI b).val = (monI m).val ∧
          (monJ hN a).val + ((monJ hN b).val - ((monK hN m).val - (monK hN a).val - (monK hN b).val)) = (monJ hN m).val) := by
        intro hcond
        apply hm
        rw [← monIdx_eta hN m]
        congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
      rw [if_neg hneg, fpOfNat_zero, fpMul_zero]
    · rw [if_neg hlc, fpOfNat_zero, fpMul_zero]

private theorem prim_heis_vanish_mixed {p N : Nat} (hp : 1 < p) (hN : 0 < N) (hpow : IsPPowerLike p N)
    (v : Fin (heisenbergCoalg p N hp hN).dim → Fin p) (hv : IsPrim hp (heisenbergCoalg p N hp hN) v) :
    (∀ i j : Fin N, 0 < i.val → 0 < j.val → v (monIdx i j ⟨0, hN⟩) = fpZero (Nat.lt_trans Nat.zero_lt_one hp)) ∧
    (∀ i j k : Fin N, (0 < i.val ∨ 0 < j.val) → 0 < k.val → v (monIdx i j k) = fpZero (Nat.lt_trans Nat.zero_lt_one hp)) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  let C := heisenbergCoalg p N hp hN
  constructor
  · intro i j hi hj
    let a : Fin C.dim := monIdx ⟨0, hN⟩ j ⟨0, hN⟩
    let b : Fin C.dim := monIdx i ⟨0, hN⟩ ⟨0, hN⟩
    have h := hv.2 a b
    have hi_lt : (monI a).val + (monI b).val < N := by simp [a, b, monI_monIdx]
    have hj_lt : (monJ hN a).val + (monJ hN b).val < N := by simp [a, b, monJ_monIdx]
    have hk_lt : (monK hN a).val + (monK hN b).val < N := by simp [a, b, monK_monIdx, hN]
    have hc := cobarD1_heis_k3_zero hp hN hpow v a b
      (monIdx_ne_unit_of_j hj) (monIdx_ne_unit_of_i hi)
      (Or.inl (by simp [a, monI_monIdx])) hi_lt hj_lt hk_lt
    rw [h] at hc
    have hcoeff : fpOfNat hp0
        (natBinom ((monI a).val + (monI b).val) (monI a).val *
         natBinom ((monJ hN a).val + (monJ hN b).val) (monJ hN a).val *
         natBinom ((monK hN a).val + (monK hN b).val) (monK hN a).val) = fpOne hp := by
      simp [a, b, monI_monIdx, monJ_monIdx, monK_monIdx, natBinom, natBinom_self, fpOfNat_one hp]
    rw [hcoeff, fpMul_one] at hc
    have hm : monIdx ⟨(monI a).val + (monI b).val, hi_lt⟩
                     ⟨(monJ hN a).val + (monJ hN b).val, hj_lt⟩
                     ⟨(monK hN a).val + (monK hN b).val, hk_lt⟩ =
              monIdx i j ⟨0, hN⟩ := by
      congr 1 <;> apply Fin.ext <;> simp [a, b, monI_monIdx, monJ_monIdx, monK_monIdx]
    rw [hm] at hc
    exact hc.symm
  · intro i j k hij hk
    let a : Fin C.dim := monIdx i j ⟨0, hN⟩
    let b : Fin C.dim := monIdx ⟨0, hN⟩ ⟨0, hN⟩ k
    have ha : a ≠ C.unitIdx := by
      cases hij with
      | inl hi => exact monIdx_ne_unit_of_i hi
      | inr hj => exact monIdx_ne_unit_of_j hj
    have h := hv.2 a b
    have hi_lt : (monI a).val + (monI b).val < N := by simp [a, b, monI_monIdx]
    have hj_lt : (monJ hN a).val + (monJ hN b).val < N := by simp [a, b, monJ_monIdx]
    have hk_lt : (monK hN a).val + (monK hN b).val < N := by simp [a, b, monK_monIdx]
    have hc := cobarD1_heis_k3_zero hp hN hpow v a b
      ha (monIdx_ne_unit_of_k hk)
      (Or.inr (by simp [b, monJ_monIdx])) hi_lt hj_lt hk_lt
    rw [h] at hc
    have hcoeff : fpOfNat hp0
        (natBinom ((monI a).val + (monI b).val) (monI a).val *
         natBinom ((monJ hN a).val + (monJ hN b).val) (monJ hN a).val *
         natBinom ((monK hN a).val + (monK hN b).val) (monK hN a).val) = fpOne hp := by
      simp [a, b, monI_monIdx, monJ_monIdx, monK_monIdx, natBinom, natBinom_self, fpOfNat_one hp]
    rw [hcoeff, fpMul_one] at hc
    have hm : monIdx ⟨(monI a).val + (monI b).val, hi_lt⟩
                     ⟨(monJ hN a).val + (monJ hN b).val, hj_lt⟩
                     ⟨(monK hN a).val + (monK hN b).val, hk_lt⟩ =
              monIdx i j k := by
      congr 1 <;> apply Fin.ext <;> simp [a, b, monI_monIdx, monJ_monIdx, monK_monIdx]
    rw [hm] at hc
    exact hc.symm

private theorem prim_heis_vanish_z1 {p N : Nat} (hp : 1 < p) (hN : 1 < N) (hpow : IsPPowerLike p N)
    (v : Fin (heisenbergCoalg p N hp (Nat.lt_trans Nat.zero_lt_one hN)).dim → Fin p)
    (hv : IsPrim hp (heisenbergCoalg p N hp (Nat.lt_trans Nat.zero_lt_one hN)) v) :
    v (monIdx ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩ ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩ ⟨1, hN⟩) =
    fpZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have hN0 : 0 < N := Nat.lt_trans Nat.zero_lt_one hN
  let C := heisenbergCoalg p N hp hN0
  have hmix := (prim_heis_vanish_mixed hp hN0 hpow v hv).1 ⟨1, hN⟩ ⟨1, hN⟩ Nat.zero_lt_one Nat.zero_lt_one
  let a : Fin C.dim := monIdx ⟨1, hN⟩ ⟨0, hN0⟩ ⟨0, hN0⟩
  let b : Fin C.dim := monIdx ⟨0, hN0⟩ ⟨1, hN⟩ ⟨0, hN0⟩
  let target : Fin C.dim := monIdx ⟨0, hN0⟩ ⟨0, hN0⟩ ⟨1, hN⟩
  have h := hv.2 a b
  unfold cobarD1 at h
  rw [fpSum_single hp0 target] at h
  · rw [redDelta_heis_nat hp hN0 hpow,
        if_neg (fun hor => hor.elim (monIdx_ne_unit_of_i Nat.zero_lt_one) (monIdx_ne_unit_of_j Nat.zero_lt_one)), monI_monIdx, monJ_monIdx, monK_monIdx,
        monI_monIdx, monJ_monIdx, monK_monIdx, monI_monIdx, monJ_monIdx, monK_monIdx] at h
    unfold natHeis at h; dsimp only at h
    simp only [Nat.add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.le_refl, Nat.sub_self,
               and_self, natBinom, Nat.mul_one, fpOfNat_one hp, fpMul_one] at h
    exact h
  · intro m hm
    by_cases hm11 : m = (monIdx ⟨1, hN⟩ ⟨1, hN⟩ ⟨0, hN0⟩ : Fin C.dim)
    · rw [hm11, hmix, fpZero_mul]
    · rw [redDelta_heis_nat hp hN0 hpow,
          if_neg (fun hor => hor.elim (monIdx_ne_unit_of_i Nat.zero_lt_one) (monIdx_ne_unit_of_j Nat.zero_lt_one)), monI_monIdx, monJ_monIdx, monK_monIdx,
          monI_monIdx, monJ_monIdx, monK_monIdx]
      unfold natHeis; dsimp only
      rw [if_pos (Nat.zero_le _)]
      have hneg : ¬ ((monK hN0 m).val - 0 - 0 ≤ 1 ∧ (monK hN0 m).val - 0 - 0 ≤ 1 ∧
          1 - ((monK hN0 m).val - 0 - 0) + 0 = (monI m).val ∧
          0 + (1 - ((monK hN0 m).val - 0 - 0)) = (monJ hN0 m).val) := by
        intro hcond
        by_cases hk0 : (monK hN0 m).val = 0
        · apply hm11
          rw [← monIdx_eta hN0 m]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
        · apply hm
          rw [← monIdx_eta hN0 m]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
      rw [if_neg hneg, fpOfNat_zero, fpMul_zero]

private theorem ext1Dim_HStar (p : Nat) (hp : IsOddPrime p) :
    Ext1Dim (Nat.lt_of_lt_of_le (by decide) hp.1) (HStar p hp) 2 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hpow := isPPowerLike_prime hp
  unfold HStar
  let C := heisenbergCoalg p p hp1 hp0
  let ex : Fin C.dim := monIdx ⟨1, hp1⟩ ⟨0, hp0⟩ ⟨0, hp0⟩
  let ey : Fin C.dim := monIdx ⟨0, hp0⟩ ⟨1, hp1⟩ ⟨0, hp0⟩
  let basis : Fin 2 → (Fin C.dim → Fin p) := fun idx =>
    if idx.val = 0 then basisVec hp1 C ex else basisVec hp1 C ey
  have hxy : ex ≠ ey := fun h => by have := congrArg Fin.val (monIdx_inj h).1; dsimp only at this; omega
  refine ⟨basis, ?_, ?_, ?_⟩
  · intro idx
    match idx with
    | ⟨0, _⟩ => exact heis_basis_prim_x hp1 hp0 hpow ⟨1, hp1⟩ Nat.zero_lt_one (fun _ h1 h2 => by dsimp only at h2; omega)
    | ⟨1, _⟩ => exact heis_basis_prim_y hp1 hp0 hpow ⟨1, hp1⟩ Nat.zero_lt_one (fun _ h1 h2 => by dsimp only at h2; omega)
  · intro c hc idx
    have h0 := hc ex
    have h1 := hc ey
    rw [fpSum_two] at h0 h1
    simp only [basis, basisVec, Nat.reduceEqDiff, ↓reduceIte, if_pos rfl,
               if_neg hxy, if_neg (Ne.symm hxy),
               fpMul_one, fpMul_zero, fpAdd_zero, fpZero_add] at h0 h1
    match idx with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
  · intro v hv
    refine ⟨fun idx => if idx.val = 0 then v ex else v ey, fun m => ?_⟩
    by_cases hmx : m = ex
    · subst hmx
      rw [fpSum_two]
      simp only [basis, basisVec, Nat.reduceEqDiff, ↓reduceIte, if_pos rfl, if_neg hxy,
                 fpMul_one, fpMul_zero, fpAdd_zero]
    · by_cases hmy : m = ey
      · subst hmy
        rw [fpSum_two]
        simp only [basis, basisVec, Nat.reduceEqDiff, ↓reduceIte, if_pos rfl, if_neg (Ne.symm hxy),
                   fpMul_one, fpMul_zero, fpZero_add]
      · rw [fpSum_two]
        simp only [basis, basisVec, Nat.reduceEqDiff, ↓reduceIte, if_neg hmx, if_neg hmy,
                   fpMul_zero, fpAdd_zero]
        rw [← monIdx_eta hp0 m]
        let i := monI m; let j := monJ hp0 m; let k := monK hp0 m
        change v (monIdx i j k) = fpZero hp0
        by_cases hk0 : k.val = 0
        · have hk_eq : k = ⟨0, hp0⟩ := Fin.ext hk0
          rw [hk_eq]
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, hp0⟩ := Fin.ext hi0
            rw [hi_eq]
            by_cases hj0 : j.val = 0
            · have hj_eq : j = ⟨0, hp0⟩ := Fin.ext hj0
              rw [hj_eq]
              exact (inAug_std_iff (heisenbergCoalg_hasStdEps hp1 hp0) v).mp hv.1
            · have hj2 : 2 ≤ j.val := by
                by_cases hj1 : j.val = 1
                · exfalso; apply hmy; rw [← monIdx_eta hp0 m]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
                · omega
              let a : Fin C.dim := monIdx ⟨0, hp0⟩ ⟨1, hp1⟩ ⟨0, hp0⟩
              let b : Fin C.dim := monIdx ⟨0, hp0⟩ ⟨j.val - 1, by omega⟩ ⟨0, hp0⟩
              have hi_lt : (monI a).val + (monI b).val < p := by simp [a, b, monI_monIdx, hp0]
              have hj_lt : (monJ hp0 a).val + (monJ hp0 b).val < p := by simp [a, b, monJ_monIdx]; omega
              have hk_lt : (monK hp0 a).val + (monK hp0 b).val < p := by simp [a, b, monK_monIdx, hp0]
              have hc := cobarD1_heis_k3_zero hp1 hp0 hpow v a b
                (monIdx_ne_unit_of_j Nat.zero_lt_one) (monIdx_ne_unit_of_j (by dsimp only; omega))
                (Or.inl (by simp [a, monI_monIdx])) hi_lt hj_lt hk_lt
              rw [hv.2 a b] at hc
              have hm_eq : monIdx ⟨(monI a).val + (monI b).val, hi_lt⟩
                                  ⟨(monJ hp0 a).val + (monJ hp0 b).val, hj_lt⟩
                                  ⟨(monK hp0 a).val + (monK hp0 b).val, hk_lt⟩ =
                           monIdx ⟨0, hp0⟩ j ⟨0, hp0⟩ := by
                congr 1 <;> apply Fin.ext <;> simp [a, b, monI_monIdx, monJ_monIdx, monK_monIdx] <;> omega
              rw [hm_eq] at hc
              have hcoeff : fpOfNat hp0 (natBinom ((monI a).val + (monI b).val) (monI a).val *
                  natBinom ((monJ hp0 a).val + (monJ hp0 b).val) (monJ hp0 a).val *
                  natBinom ((monK hp0 a).val + (monK hp0 b).val) (monK hp0 a).val) = fpOfNat hp0 j.val := by
                simp only [a, b, monI_monIdx, monJ_monIdx, monK_monIdx, Nat.add_zero, natBinom,
                           Nat.one_mul, Nat.mul_one, natBinom_one]
                congr 1; omega
              rw [hcoeff] at hc
              cases fpMul_eq_zero_iff hp _ _ hc.symm with
              | inl h0 => exact h0
              | inr hne =>
                exfalso; have := congrArg Fin.val hne
                simp only [fpOfNat_val, fpZero_val, Nat.mod_eq_of_lt j.isLt] at this; omega
          · by_cases hj0 : j.val = 0
            · have hj_eq : j = ⟨0, hp0⟩ := Fin.ext hj0
              rw [hj_eq]
              have hi2 : 2 ≤ i.val := by
                by_cases hi1 : i.val = 1
                · exfalso; apply hmx; rw [← monIdx_eta hp0 m]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
                · omega
              let a : Fin C.dim := monIdx ⟨1, hp1⟩ ⟨0, hp0⟩ ⟨0, hp0⟩
              let b : Fin C.dim := monIdx ⟨i.val - 1, by omega⟩ ⟨0, hp0⟩ ⟨0, hp0⟩
              have hi_lt : (monI a).val + (monI b).val < p := by simp [a, b, monI_monIdx]; omega
              have hj_lt : (monJ hp0 a).val + (monJ hp0 b).val < p := by simp [a, b, monJ_monIdx, hp0]
              have hk_lt : (monK hp0 a).val + (monK hp0 b).val < p := by simp [a, b, monK_monIdx, hp0]
              have hc := cobarD1_heis_k3_zero hp1 hp0 hpow v a b
                (monIdx_ne_unit_of_i Nat.zero_lt_one) (monIdx_ne_unit_of_i (by dsimp only; omega))
                (Or.inr (by simp [b, monJ_monIdx])) hi_lt hj_lt hk_lt
              rw [hv.2 a b] at hc
              have hm_eq : monIdx ⟨(monI a).val + (monI b).val, hi_lt⟩
                                  ⟨(monJ hp0 a).val + (monJ hp0 b).val, hj_lt⟩
                                  ⟨(monK hp0 a).val + (monK hp0 b).val, hk_lt⟩ =
                           monIdx i ⟨0, hp0⟩ ⟨0, hp0⟩ := by
                congr 1 <;> apply Fin.ext <;> simp [a, b, monI_monIdx, monJ_monIdx, monK_monIdx] <;> omega
              rw [hm_eq] at hc
              have hcoeff : fpOfNat hp0 (natBinom ((monI a).val + (monI b).val) (monI a).val *
                  natBinom ((monJ hp0 a).val + (monJ hp0 b).val) (monJ hp0 a).val *
                  natBinom ((monK hp0 a).val + (monK hp0 b).val) (monK hp0 a).val) = fpOfNat hp0 i.val := by
                simp only [a, b, monI_monIdx, monJ_monIdx, monK_monIdx, Nat.add_zero, natBinom,
                           Nat.mul_one, natBinom_one]
                congr 1; omega
              rw [hcoeff] at hc
              cases fpMul_eq_zero_iff hp _ _ hc.symm with
              | inl h0 => exact h0
              | inr hne =>
                exfalso; have := congrArg Fin.val hne
                simp only [fpOfNat_val, fpZero_val, Nat.mod_eq_of_lt i.isLt] at this; omega
            · exact (prim_heis_vanish_mixed hp1 hp0 hpow v hv).1 i j (by omega) (by omega)
        · by_cases hij : 0 < i.val ∨ 0 < j.val
          · exact (prim_heis_vanish_mixed hp1 hp0 hpow v hv).2 i j k hij (by omega)
          · have hi_eq : i = ⟨0, hp0⟩ := Fin.ext (by dsimp only; omega)
            have hj_eq : j = ⟨0, hp0⟩ := Fin.ext (by dsimp only; omega)
            rw [hi_eq, hj_eq]
            by_cases hk1 : k.val = 1
            · have hk_eq : k = ⟨1, hp1⟩ := Fin.ext hk1
              rw [hk_eq]
              exact prim_heis_vanish_z1 hp1 hp1 hpow v hv
            · have hk2 : 2 ≤ k.val := by omega
              let a : Fin C.dim := monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨1, hp1⟩
              let b : Fin C.dim := monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨k.val - 1, by omega⟩
              have hi_lt : (monI a).val + (monI b).val < p := by simp [a, b, monI_monIdx, hp0]
              have hj_lt : (monJ hp0 a).val + (monJ hp0 b).val < p := by simp [a, b, monJ_monIdx, hp0]
              have hk_lt : (monK hp0 a).val + (monK hp0 b).val < p := by simp [a, b, monK_monIdx]; omega
              have hc := cobarD1_heis_k3_zero hp1 hp0 hpow v a b
                (monIdx_ne_unit_of_k Nat.zero_lt_one) (monIdx_ne_unit_of_k (by dsimp only; omega))
                (Or.inl (by simp [a, monI_monIdx])) hi_lt hj_lt hk_lt
              rw [hv.2 a b] at hc
              have hm_eq : monIdx ⟨(monI a).val + (monI b).val, hi_lt⟩
                                  ⟨(monJ hp0 a).val + (monJ hp0 b).val, hj_lt⟩
                                  ⟨(monK hp0 a).val + (monK hp0 b).val, hk_lt⟩ =
                           monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ k := by
                congr 1 <;> apply Fin.ext <;> simp [a, b, monI_monIdx, monJ_monIdx, monK_monIdx] <;> omega
              rw [hm_eq] at hc
              have hcoeff : fpOfNat hp0 (natBinom ((monI a).val + (monI b).val) (monI a).val *
                  natBinom ((monJ hp0 a).val + (monJ hp0 b).val) (monJ hp0 a).val *
                  natBinom ((monK hp0 a).val + (monK hp0 b).val) (monK hp0 a).val) = fpOfNat hp0 k.val := by
                simp only [a, b, monI_monIdx, monJ_monIdx, monK_monIdx, Nat.add_zero, natBinom,
                           Nat.one_mul, natBinom_one]
                congr 1; omega
              rw [hcoeff] at hc
              cases fpMul_eq_zero_iff hp _ _ hc.symm with
              | inl h0 => exact h0
              | inr hne =>
                exfalso; have := congrArg Fin.val hne
                simp only [fpOfNat_val, fpZero_val, Nat.mod_eq_of_lt k.isLt] at this; omega

private theorem ext1Dim_BStar (p : Nat) (hp : IsOddPrime p) :
    Ext1Dim (Nat.lt_of_lt_of_le (by decide) hp.1) (BStar p hp) 4 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hN0 : 0 < p * p := Nat.mul_pos hp0 hp0
  have hN1 : 1 < p * p := Nat.lt_trans hp1 (by
    calc p = p * 1 := (Nat.mul_one p).symm
      _ < p * p := Nat.mul_lt_mul_of_pos_left hp1 hp0)
  have hplt : p < p * p := by
    calc p = p * 1 := (Nat.mul_one p).symm
      _ < p * p := Nat.mul_lt_mul_of_pos_left hp1 hp0
  have hpow := isPPowerLike_sq hp
  unfold BStar
  let C := heisenbergCoalg p (p * p) hp1 hN0
  let e0 : Fin C.dim := monIdx ⟨1, hN1⟩ ⟨0, hN0⟩ ⟨0, hN0⟩
  let e1 : Fin C.dim := monIdx ⟨0, hN0⟩ ⟨1, hN1⟩ ⟨0, hN0⟩
  let e2 : Fin C.dim := monIdx ⟨p, hplt⟩ ⟨0, hN0⟩ ⟨0, hN0⟩
  let e3 : Fin C.dim := monIdx ⟨0, hN0⟩ ⟨p, hplt⟩ ⟨0, hN0⟩
  let basis : Fin 4 → (Fin C.dim → Fin p) := fun idx =>
    if idx.val = 0 then basisVec hp1 C e0
    else if idx.val = 1 then basisVec hp1 C e1
    else if idx.val = 2 then basisVec hp1 C e2
    else basisVec hp1 C e3
  have hne01 : e0 ≠ e1 := fun h => by have := congrArg Fin.val (monIdx_inj h).1; dsimp only at this; omega
  have hne02 : e0 ≠ e2 := fun h => by have := congrArg Fin.val (monIdx_inj h).1; dsimp only at this; have := hp.1; omega
  have hne03 : e0 ≠ e3 := fun h => by have := congrArg Fin.val (monIdx_inj h).1; dsimp only at this; omega
  have hne12 : e1 ≠ e2 := fun h => by have := congrArg Fin.val (monIdx_inj h).2.1; dsimp only at this; omega
  have hne13 : e1 ≠ e3 := fun h => by have := congrArg Fin.val (monIdx_inj h).2.1; dsimp only at this; have := hp.1; omega
  have hne23 : e2 ≠ e3 := fun h => by have := congrArg Fin.val (monIdx_inj h).1; dsimp only at this; have := hp.1; omega
  refine ⟨basis, ?_, ?_, ?_⟩
  · intro idx
    match idx with
    | ⟨0, _⟩ => exact heis_basis_prim_x hp1 hN0 hpow ⟨1, hN1⟩ Nat.zero_lt_one (fun _ h1 h2 => by dsimp only at h2; omega)
    | ⟨1, _⟩ => exact heis_basis_prim_y hp1 hN0 hpow ⟨1, hN1⟩ Nat.zero_lt_one (fun _ h1 h2 => by dsimp only at h2; omega)
    | ⟨2, _⟩ => exact heis_basis_prim_x hp1 hN0 hpow ⟨p, hplt⟩ hp0 (fun t ht1 ht2 => natBinom_prime_dvd hp ht1 ht2)
    | ⟨3, _⟩ => exact heis_basis_prim_y hp1 hN0 hpow ⟨p, hplt⟩ hp0 (fun t ht1 ht2 => natBinom_prime_dvd hp ht1 ht2)
  · intro c hc idx
    have h0 := hc e0; have h1 := hc e1; have h2 := hc e2; have h3 := hc e3
    rw [fpSum_four] at h0 h1 h2 h3
    simp only [basis, basisVec, Nat.reduceEqDiff, ↓reduceIte, if_pos rfl,
               if_neg hne01, if_neg hne02, if_neg hne03, if_neg hne12, if_neg hne13, if_neg hne23,
               if_neg (Ne.symm hne01), if_neg (Ne.symm hne02), if_neg (Ne.symm hne03),
               if_neg (Ne.symm hne12), if_neg (Ne.symm hne13), if_neg (Ne.symm hne23),
               fpMul_one, fpMul_zero, fpAdd_zero, fpZero_add] at h0 h1 h2 h3
    match idx with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
  · intro v hv
    refine ⟨fun idx => if idx.val = 0 then v e0 else if idx.val = 1 then v e1 else if idx.val = 2 then v e2 else v e3, fun m => ?_⟩
    by_cases hm0 : m = e0
    · subst hm0
      rw [fpSum_four]
      simp only [basis, basisVec, Nat.reduceEqDiff, ↓reduceIte, if_pos rfl,
                 if_neg hne01, if_neg hne02, if_neg hne03, fpMul_one, fpMul_zero, fpAdd_zero]
    · by_cases hm1 : m = e1
      · subst hm1
        rw [fpSum_four]
        simp only [basis, basisVec, Nat.reduceEqDiff, ↓reduceIte, if_pos rfl,
                   if_neg (Ne.symm hne01), if_neg hne12, if_neg hne13, fpMul_one, fpMul_zero, fpAdd_zero, fpZero_add]
      · by_cases hm2 : m = e2
        · subst hm2
          rw [fpSum_four]
          simp only [basis, basisVec, Nat.reduceEqDiff, ↓reduceIte, if_pos rfl,
                     if_neg (Ne.symm hne02), if_neg (Ne.symm hne12), if_neg hne23, fpMul_one, fpMul_zero, fpAdd_zero, fpZero_add]
        · by_cases hm3 : m = e3
          · subst hm3
            rw [fpSum_four]
            simp only [basis, basisVec, Nat.reduceEqDiff, ↓reduceIte, if_pos rfl,
                       if_neg (Ne.symm hne03), if_neg (Ne.symm hne13), if_neg (Ne.symm hne23), fpMul_one, fpMul_zero, fpZero_add]
          · rw [fpSum_four]
            simp only [basis, basisVec, Nat.reduceEqDiff, ↓reduceIte, if_neg hm0, if_neg hm1, if_neg hm2, if_neg hm3,
                       fpMul_zero, fpAdd_zero]
            have hcoeff_nonzero : ∀ n : Nat, 2 ≤ n → n < p * p → n ≠ p →
                ∃ r : Nat, 0 < r ∧ r < n ∧ ¬ (p ∣ natBinom n r) := by
              intro n hn2 hnlt hnp
              by_cases hmod : n % p = 0
              · refine ⟨p, hp0, ?_, ?_⟩
                · have hge : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_iff_mod_eq_zero.mpr hmod)
                  omega
                · intro hdvd
                  have hq : n = (n / p) * p := by
                    have := Nat.div_add_mod n p
                    rw [hmod, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
                  have hq2 : 2 ≤ n / p := by
                    have hge : p < n := by
                      have := Nat.le_of_dvd (by omega) (Nat.dvd_iff_mod_eq_zero.mpr hmod); omega
                    have : 1 < n / p := by
                      rw [hq] at hge
                      have : 1 * p < (n / p) * p := by rw [Nat.one_mul]; exact hge
                      exact Nat.lt_of_mul_lt_mul_right this
                    omega
                  have hqlt : n / p < p := Nat.div_lt_of_lt_mul hnlt
                  have hbm := natBinom_mul_p_mod hp (n / p) p
                  rw [← hq, Nat.mod_self, if_pos rfl, Nat.div_self hp0, natBinom_one,
                      Nat.dvd_iff_mod_eq_zero.mp hdvd, Nat.mod_eq_of_lt hqlt] at hbm
                  omega
              · refine ⟨1, Nat.zero_lt_one, by omega, ?_⟩
                rw [natBinom_one, Nat.dvd_iff_mod_eq_zero]; exact hmod
            rw [← monIdx_eta hN0 m]
            let i := monI m; let j := monJ hN0 m; let k := monK hN0 m
            change v (monIdx i j k) = fpZero hp0
            by_cases hk0 : k.val = 0
            · have hk_eq : k = ⟨0, hN0⟩ := Fin.ext hk0
              rw [hk_eq]
              by_cases hi0 : i.val = 0
              · have hi_eq : i = ⟨0, hN0⟩ := Fin.ext hi0
                rw [hi_eq]
                by_cases hj0 : j.val = 0
                · have hj_eq : j = ⟨0, hN0⟩ := Fin.ext hj0
                  rw [hj_eq]
                  exact (inAug_std_iff (heisenbergCoalg_hasStdEps hp1 hN0) v).mp hv.1
                · have hj2 : 2 ≤ j.val ∧ j.val ≠ p := by
                    constructor
                    · by_cases hj1 : j.val = 1
                      · exfalso; apply hm1; rw [← monIdx_eta hN0 m]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
                      · omega
                    · intro hjp; apply hm3; rw [← monIdx_eta hN0 m]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
                  obtain ⟨r, hr0, hrlt, hndvd⟩ := hcoeff_nonzero j.val hj2.1 j.isLt hj2.2
                  let a : Fin C.dim := monIdx ⟨0, hN0⟩ ⟨r, Nat.lt_trans hrlt j.isLt⟩ ⟨0, hN0⟩
                  let b : Fin C.dim := monIdx ⟨0, hN0⟩ ⟨j.val - r, by omega⟩ ⟨0, hN0⟩
                  have hi_lt : (monI a).val + (monI b).val < p * p := by simp [a, b, monI_monIdx, hN0]
                  have hj_lt : (monJ hN0 a).val + (monJ hN0 b).val < p * p := by simp [a, b, monJ_monIdx]; omega
                  have hk_lt : (monK hN0 a).val + (monK hN0 b).val < p * p := by simp [a, b, monK_monIdx, hN0]
                  have hc := cobarD1_heis_k3_zero hp1 hN0 hpow v a b
                    (monIdx_ne_unit_of_j hr0) (monIdx_ne_unit_of_j (by dsimp only; omega))
                    (Or.inl (by simp [a, monI_monIdx])) hi_lt hj_lt hk_lt
                  rw [hv.2 a b] at hc
                  have hm_eq : monIdx ⟨(monI a).val + (monI b).val, hi_lt⟩
                                      ⟨(monJ hN0 a).val + (monJ hN0 b).val, hj_lt⟩
                                      ⟨(monK hN0 a).val + (monK hN0 b).val, hk_lt⟩ =
                               monIdx ⟨0, hN0⟩ j ⟨0, hN0⟩ := by
                    congr 1 <;> apply Fin.ext <;> simp [a, b, monI_monIdx, monJ_monIdx, monK_monIdx] <;> omega
                  rw [hm_eq] at hc
                  have hcoeff : fpOfNat hp0 (natBinom ((monI a).val + (monI b).val) (monI a).val *
                      natBinom ((monJ hN0 a).val + (monJ hN0 b).val) (monJ hN0 a).val *
                      natBinom ((monK hN0 a).val + (monK hN0 b).val) (monK hN0 a).val) = fpOfNat hp0 (natBinom j.val r) := by
                    simp only [a, b, monI_monIdx, monJ_monIdx, monK_monIdx, Nat.add_zero, natBinom, Nat.one_mul, Nat.mul_one]
                    congr 2; omega
                  rw [hcoeff] at hc
                  cases fpMul_eq_zero_iff hp _ _ hc.symm with
                  | inl h0 => exact h0
                  | inr hne =>
                    exfalso; apply hndvd
                    exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val hne)
              · by_cases hj0 : j.val = 0
                · have hj_eq : j = ⟨0, hN0⟩ := Fin.ext hj0
                  rw [hj_eq]
                  have hi2 : 2 ≤ i.val ∧ i.val ≠ p := by
                    constructor
                    · by_cases hi1 : i.val = 1
                      · exfalso; apply hm0; rw [← monIdx_eta hN0 m]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
                      · omega
                    · intro hip; apply hm2; rw [← monIdx_eta hN0 m]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
                  obtain ⟨r, hr0, hrlt, hndvd⟩ := hcoeff_nonzero i.val hi2.1 i.isLt hi2.2
                  let a : Fin C.dim := monIdx ⟨r, Nat.lt_trans hrlt i.isLt⟩ ⟨0, hN0⟩ ⟨0, hN0⟩
                  let b : Fin C.dim := monIdx ⟨i.val - r, by omega⟩ ⟨0, hN0⟩ ⟨0, hN0⟩
                  have hi_lt : (monI a).val + (monI b).val < p * p := by simp [a, b, monI_monIdx]; omega
                  have hj_lt : (monJ hN0 a).val + (monJ hN0 b).val < p * p := by simp [a, b, monJ_monIdx, hN0]
                  have hk_lt : (monK hN0 a).val + (monK hN0 b).val < p * p := by simp [a, b, monK_monIdx, hN0]
                  have hc := cobarD1_heis_k3_zero hp1 hN0 hpow v a b
                    (monIdx_ne_unit_of_i hr0) (monIdx_ne_unit_of_i (by dsimp only; omega))
                    (Or.inr (by simp [b, monJ_monIdx])) hi_lt hj_lt hk_lt
                  rw [hv.2 a b] at hc
                  have hm_eq : monIdx ⟨(monI a).val + (monI b).val, hi_lt⟩
                                      ⟨(monJ hN0 a).val + (monJ hN0 b).val, hj_lt⟩
                                      ⟨(monK hN0 a).val + (monK hN0 b).val, hk_lt⟩ =
                               monIdx i ⟨0, hN0⟩ ⟨0, hN0⟩ := by
                    congr 1 <;> apply Fin.ext <;> simp [a, b, monI_monIdx, monJ_monIdx, monK_monIdx] <;> omega
                  rw [hm_eq] at hc
                  have hcoeff : fpOfNat hp0 (natBinom ((monI a).val + (monI b).val) (monI a).val *
                      natBinom ((monJ hN0 a).val + (monJ hN0 b).val) (monJ hN0 a).val *
                      natBinom ((monK hN0 a).val + (monK hN0 b).val) (monK hN0 a).val) = fpOfNat hp0 (natBinom i.val r) := by
                    simp only [a, b, monI_monIdx, monJ_monIdx, monK_monIdx, Nat.add_zero, natBinom, Nat.mul_one]
                    congr 2; omega
                  rw [hcoeff] at hc
                  cases fpMul_eq_zero_iff hp _ _ hc.symm with
                  | inl h0 => exact h0
                  | inr hne =>
                    exfalso; apply hndvd
                    exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val hne)
                · exact (prim_heis_vanish_mixed hp1 hN0 hpow v hv).1 i j (by omega) (by omega)
            · by_cases hij : 0 < i.val ∨ 0 < j.val
              · exact (prim_heis_vanish_mixed hp1 hN0 hpow v hv).2 i j k hij (by omega)
              · have hi_eq : i = ⟨0, hN0⟩ := Fin.ext (by dsimp only; omega)
                have hj_eq : j = ⟨0, hN0⟩ := Fin.ext (by dsimp only; omega)
                rw [hi_eq, hj_eq]
                by_cases hk1 : k.val = 1
                · have hk_eq : k = ⟨1, hN1⟩ := Fin.ext hk1
                  rw [hk_eq]
                  exact prim_heis_vanish_z1 hp1 hN1 hpow v hv
                · by_cases hkp : k.val = p
                  · have hk_eq : k = ⟨p, hplt⟩ := Fin.ext hkp
                    rw [hk_eq]
                    let a : Fin C.dim := monIdx ⟨p, hplt⟩ ⟨0, hN0⟩ ⟨0, hN0⟩
                    let b : Fin C.dim := monIdx ⟨0, hN0⟩ ⟨p, hplt⟩ ⟨0, hN0⟩
                    let target : Fin C.dim := monIdx ⟨0, hN0⟩ ⟨0, hN0⟩ ⟨p, hplt⟩
                    have h := hv.2 a b
                    unfold cobarD1 at h
                    rw [fpSum_single hp0 target] at h
                    · rw [redDelta_heis_nat hp1 hN0 hpow,
                          if_neg (fun hor => hor.elim (monIdx_ne_unit_of_i hp0) (monIdx_ne_unit_of_j hp0)), monI_monIdx, monJ_monIdx, monK_monIdx,
                          monI_monIdx, monJ_monIdx, monK_monIdx, monI_monIdx, monJ_monIdx, monK_monIdx] at h
                      unfold natHeis at h; dsimp only at h
                      simp only [Nat.add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.le_refl, Nat.sub_self,
                                 and_self, natBinom, Nat.mul_one, fpOfNat_one hp1, fpMul_one] at h
                      exact h
                    · intro m' hm'
                      by_cases hmix' : 0 < (monI m').val ∧ 0 < (monJ hN0 m').val
                      · rw [← monIdx_eta hN0 m']
                        by_cases hmk0 : (monK hN0 m').val = 0
                        · have heq : monK hN0 m' = ⟨0, hN0⟩ := Fin.ext hmk0
                          rw [heq, (prim_heis_vanish_mixed hp1 hN0 hpow v hv).1 _ _ hmix'.1 hmix'.2, fpZero_mul]
                        · rw [(prim_heis_vanish_mixed hp1 hN0 hpow v hv).2 _ _ _ (Or.inl hmix'.1) (by omega), fpZero_mul]
                      · rw [redDelta_heis_nat hp1 hN0 hpow,
                            if_neg (fun hor => hor.elim (monIdx_ne_unit_of_i hp0) (monIdx_ne_unit_of_j hp0)), monI_monIdx, monJ_monIdx, monK_monIdx,
                            monI_monIdx, monJ_monIdx, monK_monIdx]
                        unfold natHeis; dsimp only
                        rw [if_pos (Nat.zero_le _)]
                        have hneg : ¬ ((monK hN0 m').val - 0 - 0 ≤ p ∧ (monK hN0 m').val - 0 - 0 ≤ p ∧
                            p - ((monK hN0 m').val - 0 - 0) + 0 = (monI m').val ∧
                            0 + (p - ((monK hN0 m').val - 0 - 0)) = (monJ hN0 m').val) := by
                          intro hcond
                          by_cases hkp' : (monK hN0 m').val = p
                          · apply hm'; rw [← monIdx_eta hN0 m']; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
                          · omega
                        rw [if_neg hneg, fpOfNat_zero, fpMul_zero]
                  · obtain ⟨r, hr0, hrlt, hndvd⟩ := hcoeff_nonzero k.val (by omega) k.isLt hkp
                    let a : Fin C.dim := monIdx ⟨0, hN0⟩ ⟨0, hN0⟩ ⟨r, Nat.lt_trans hrlt k.isLt⟩
                    let b : Fin C.dim := monIdx ⟨0, hN0⟩ ⟨0, hN0⟩ ⟨k.val - r, by omega⟩
                    have hi_lt : (monI a).val + (monI b).val < p * p := by simp [a, b, monI_monIdx, hN0]
                    have hj_lt : (monJ hN0 a).val + (monJ hN0 b).val < p * p := by simp [a, b, monJ_monIdx, hN0]
                    have hk_lt : (monK hN0 a).val + (monK hN0 b).val < p * p := by simp [a, b, monK_monIdx]; omega
                    have hc := cobarD1_heis_k3_zero hp1 hN0 hpow v a b
                      (monIdx_ne_unit_of_k hr0) (monIdx_ne_unit_of_k (by dsimp only; omega))
                      (Or.inl (by simp [a, monI_monIdx])) hi_lt hj_lt hk_lt
                    rw [hv.2 a b] at hc
                    have hm_eq : monIdx ⟨(monI a).val + (monI b).val, hi_lt⟩
                                        ⟨(monJ hN0 a).val + (monJ hN0 b).val, hj_lt⟩
                                        ⟨(monK hN0 a).val + (monK hN0 b).val, hk_lt⟩ =
                                 monIdx ⟨0, hN0⟩ ⟨0, hN0⟩ k := by
                      congr 1 <;> apply Fin.ext <;> simp [a, b, monI_monIdx, monJ_monIdx, monK_monIdx] <;> omega
                    rw [hm_eq] at hc
                    have hcoeff : fpOfNat hp0 (natBinom ((monI a).val + (monI b).val) (monI a).val *
                        natBinom ((monJ hN0 a).val + (monJ hN0 b).val) (monJ hN0 a).val *
                        natBinom ((monK hN0 a).val + (monK hN0 b).val) (monK hN0 a).val) = fpOfNat hp0 (natBinom k.val r) := by
                      simp only [a, b, monI_monIdx, monJ_monIdx, monK_monIdx, Nat.add_zero, natBinom, Nat.one_mul]
                      congr 2; omega
                    rw [hcoeff] at hc
                    cases fpMul_eq_zero_iff hp _ _ hc.symm with
                    | inl h0 => exact h0
                    | inr hne =>
                      exfalso; apply hndvd
                      exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val hne)

private theorem fpSum_cast {p m n : Nat} (hp : 0 < p) (h : m = n) (f : Fin m → Fin p) :
    fpSum hp f = fpSum hp (fun i : Fin n => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem fpSum_add_idx {p m n : Nat} (hp : 0 < p) (f : Fin (m + n) → Fin p) :
    fpSum hp f =
    fpAdd (fpSum hp (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩))
          (fpSum hp (fun j : Fin n => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)) := by
  induction m with
  | zero =>
    rw [fpSum_cast hp (Nat.zero_add n)]
    simp only [fpSum, fpZero_add]
    apply fpSum_congr; intro j; congr 1; apply Fin.ext; dsimp only; omega
  | succ m ih =>
    rw [fpSum_cast hp (Nat.succ_add m n)]
    simp only [fpSum, Fin.val_succ]
    rw [ih (fun k : Fin (m + n) => f ⟨k.val + 1, by omega⟩), fpAdd_assoc]
    congr 1
    congr 1
    apply fpSum_congr; intro j; congr 1; apply Fin.ext; dsimp only; omega

private theorem coalgTensor_hasStdEps {p : Nat} {hp : 1 < p} {C D : RawCoalg p} {hD : 0 < D.dim}
    (hCeps : HasStdEps hp C) (hDeps : HasStdEps hp D) :
    HasStdEps hp (coalgTensor C D hD) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  unfold HasStdEps coalgTensor; dsimp only
  intro m
  rw [hCeps, hDeps]
  by_cases hm : m = pairIdx C.unitIdx D.unitIdx
  · rw [hm, pairFst_pairIdx, pairSnd_pairIdx, if_pos rfl, if_pos rfl, if_pos rfl, fpMul_one]
  · rw [if_neg hm]
    by_cases h1 : pairFst m = C.unitIdx
    · have h2 : pairSnd hD m ≠ D.unitIdx := by
        intro h2; apply hm; rw [← pairIdx_eta hD m, h1, h2]
      rw [if_pos h1, if_neg h2, fpMul_zero]
    · rw [if_neg h1, fpZero_mul]

private theorem delta_unit_right_std {p : Nat} {hp : 1 < p} {C : RawCoalg p}
    (hC : IsCoalg hp C) (heps : HasStdEps hp C) (m a : Fin C.dim) :
    C.delta m a C.unitIdx = if m = a then fpOne hp else fpZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have h := hC.2.2.2.2 m a
  rw [fpSum_single hp0 C.unitIdx _ (fun b hb => by rw [heps b, if_neg hb, fpMul_zero]),
      heps C.unitIdx, if_pos rfl, fpMul_one] at h
  exact h

private theorem delta_unit_left_std {p : Nat} {hp : 1 < p} {C : RawCoalg p}
    (hC : IsCoalg hp C) (heps : HasStdEps hp C) (m b : Fin C.dim) :
    C.delta m C.unitIdx b = if m = b then fpOne hp else fpZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have h := hC.2.2.2.1 m b
  rw [fpSum_single hp0 C.unitIdx _ (fun a ha => by rw [heps a, if_neg ha, fpZero_mul]),
      heps C.unitIdx, if_pos rfl, fpOne_mul] at h
  exact h

private theorem coalgTensor_isCoalg {p : Nat} {hp : 1 < p} {C D : RawCoalg p} {hD : 0 < D.dim}
    (hC : IsCoalg hp C) (hDc : IsCoalg hp D) :
    IsCoalg hp (coalgTensor C D hD) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  unfold IsCoalg coalgTensor; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pairFst_pairIdx, pairSnd_pairIdx, hC.1, hDc.1, fpMul_one]
  · intro a b
    rw [pairFst_pairIdx, pairSnd_pairIdx, hC.2.1, hDc.2.1]
    by_cases h : a = pairIdx C.unitIdx D.unitIdx ∧ b = pairIdx C.unitIdx D.unitIdx
    · rw [if_pos h, h.1, h.2, pairFst_pairIdx, pairSnd_pairIdx,
          if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, fpMul_one]
    · rw [if_neg h]
      by_cases h1 : pairFst a = C.unitIdx ∧ pairFst b = C.unitIdx
      · have h2 : ¬ (pairSnd hD a = D.unitIdx ∧ pairSnd hD b = D.unitIdx) := by
          intro h2; apply h
          exact ⟨by rw [← pairIdx_eta hD a, h1.1, h2.1], by rw [← pairIdx_eta hD b, h1.2, h2.2]⟩
        rw [if_pos h1, if_neg h2, fpMul_zero]
      · rw [if_neg h1, fpZero_mul]
  · intro m a b c
    rw [fpSum_pair hp0, fpSum_pair hp0]
    have hlhs : ∀ x1, fpSum hp0 (fun x2 =>
        fpMul (fpMul (C.delta (pairFst m) (pairFst (pairIdx x1 x2)) (pairFst c))
                     (D.delta (pairSnd hD m) (pairSnd hD (pairIdx x1 x2)) (pairSnd hD c)))
              (fpMul (C.delta (pairFst (pairIdx x1 x2)) (pairFst a) (pairFst b))
                     (D.delta (pairSnd hD (pairIdx x1 x2)) (pairSnd hD a) (pairSnd hD b)))) =
        fpMul (fpMul (C.delta (pairFst m) x1 (pairFst c)) (C.delta x1 (pairFst a) (pairFst b)))
              (fpSum hp0 (fun x2 => fpMul (D.delta (pairSnd hD m) x2 (pairSnd hD c)) (D.delta x2 (pairSnd hD a) (pairSnd hD b)))) := by
      intro x1
      rw [← fpSum_mul_left]
      apply fpSum_congr; intro x2
      rw [pairFst_pairIdx, pairSnd_pairIdx]
      rw [fpMul_assoc, fpMul_assoc]
      congr 1
      rw [← fpMul_assoc, fpMul_comm (D.delta (pairSnd hD m) x2 (pairSnd hD c)), fpMul_assoc]
    have hrhs : ∀ y1, fpSum hp0 (fun y2 =>
        fpMul (fpMul (C.delta (pairFst m) (pairFst a) (pairFst (pairIdx y1 y2)))
                     (D.delta (pairSnd hD m) (pairSnd hD a) (pairSnd hD (pairIdx y1 y2))))
              (fpMul (C.delta (pairFst (pairIdx y1 y2)) (pairFst b) (pairFst c))
                     (D.delta (pairSnd hD (pairIdx y1 y2)) (pairSnd hD b) (pairSnd hD c)))) =
        fpMul (fpMul (C.delta (pairFst m) (pairFst a) y1) (C.delta y1 (pairFst b) (pairFst c)))
              (fpSum hp0 (fun y2 => fpMul (D.delta (pairSnd hD m) (pairSnd hD a) y2) (D.delta y2 (pairSnd hD b) (pairSnd hD c)))) := by
      intro y1
      rw [← fpSum_mul_left]
      apply fpSum_congr; intro y2
      rw [pairFst_pairIdx, pairSnd_pairIdx]
      rw [fpMul_assoc, fpMul_assoc]
      congr 1
      rw [← fpMul_assoc, fpMul_comm (D.delta (pairSnd hD m) (pairSnd hD a) y2), fpMul_assoc]
    rw [fpSum_congr hp0 hlhs, fpSum_congr hp0 hrhs, fpSum_mul_right, fpSum_mul_right,
        hC.2.2.1, hDc.2.2.1]
  · intro m b
    rw [fpSum_pair hp0]
    have hstep : ∀ a1, fpSum hp0 (fun a2 =>
        fpMul (fpMul (C.eps (pairFst (pairIdx a1 a2))) (D.eps (pairSnd hD (pairIdx a1 a2))))
              (fpMul (C.delta (pairFst m) (pairFst (pairIdx a1 a2)) (pairFst b))
                     (D.delta (pairSnd hD m) (pairSnd hD (pairIdx a1 a2)) (pairSnd hD b)))) =
        fpMul (fpMul (C.eps a1) (C.delta (pairFst m) a1 (pairFst b)))
              (fpSum hp0 (fun a2 => fpMul (D.eps a2) (D.delta (pairSnd hD m) a2 (pairSnd hD b)))) := by
      intro a1
      rw [← fpSum_mul_left]
      apply fpSum_congr; intro a2
      rw [pairFst_pairIdx, pairSnd_pairIdx, fpMul_assoc, fpMul_assoc]
      congr 1; rw [← fpMul_assoc, fpMul_comm (D.eps a2), fpMul_assoc]
    rw [fpSum_congr hp0 hstep, fpSum_mul_right, hC.2.2.2.1, hDc.2.2.2.1]
    by_cases hmb : m = b
    · rw [hmb, if_pos rfl, if_pos rfl, if_pos rfl, fpMul_one]
    · rw [if_neg hmb]
      by_cases h1 : pairFst m = pairFst b
      · have h2 : pairSnd hD m ≠ pairSnd hD b := by
          intro h2; apply hmb; rw [← pairIdx_eta hD m, ← pairIdx_eta hD b, h1, h2]
        rw [if_pos h1, if_neg h2, fpMul_zero]
      · rw [if_neg h1, fpZero_mul]
  · intro m a
    rw [fpSum_pair hp0]
    have hstep : ∀ b1, fpSum hp0 (fun b2 =>
        fpMul (fpMul (C.delta (pairFst m) (pairFst a) (pairFst (pairIdx b1 b2)))
                     (D.delta (pairSnd hD m) (pairSnd hD a) (pairSnd hD (pairIdx b1 b2))))
              (fpMul (C.eps (pairFst (pairIdx b1 b2))) (D.eps (pairSnd hD (pairIdx b1 b2))))) =
        fpMul (fpMul (C.delta (pairFst m) (pairFst a) b1) (C.eps b1))
              (fpSum hp0 (fun b2 => fpMul (D.delta (pairSnd hD m) (pairSnd hD a) b2) (D.eps b2))) := by
      intro b1
      rw [← fpSum_mul_left]
      apply fpSum_congr; intro b2
      rw [pairFst_pairIdx, pairSnd_pairIdx, fpMul_assoc, fpMul_assoc]
      congr 1; rw [← fpMul_assoc, fpMul_comm (D.delta (pairSnd hD m) (pairSnd hD a) b2), fpMul_assoc]
    rw [fpSum_congr hp0 hstep, fpSum_mul_right, hC.2.2.2.2, hDc.2.2.2.2]
    by_cases hma : m = a
    · rw [hma, if_pos rfl, if_pos rfl, if_pos rfl, fpMul_one]
    · rw [if_neg hma]
      by_cases h1 : pairFst m = pairFst a
      · have h2 : pairSnd hD m ≠ pairSnd hD a := by
          intro h2; apply hma; rw [← pairIdx_eta hD m, ← pairIdx_eta hD a, h1, h2]
        rw [if_pos h1, if_neg h2, fpMul_zero]
      · rw [if_neg h1, fpZero_mul]

private theorem fpSum_eq_zero {p n : Nat} (hp : 0 < p) {f : Fin n → Fin p}
    (hf : ∀ i, f i = fpZero hp) : fpSum hp f = fpZero hp := by
  rw [fpSum_congr hp hf, fpSum_zero]

private theorem redDelta_tensor_std {p : Nat} {hp : 1 < p} {C D : RawCoalg p} {hD : 0 < D.dim}
    (hC : IsCoalg hp C) (hDc : IsCoalg hp D)
    (hCeps : HasStdEps hp C) (hDeps : HasStdEps hp D)
    (m a b : Fin (C.dim * D.dim)) :
    redDelta hp (coalgTensor C D hD) m a b =
    if a = pairIdx C.unitIdx D.unitIdx ∨ b = pairIdx C.unitIdx D.unitIdx
    then fpZero (Nat.lt_trans Nat.zero_lt_one hp)
    else fpMul (C.delta (pairFst m) (pairFst a) (pairFst b))
               (D.delta (pairSnd hD m) (pairSnd hD a) (pairSnd hD b)) :=
  redDelta_std (coalgTensor_isCoalg hC hDc) (coalgTensor_hasStdEps hCeps hDeps) m a b

private theorem ext1Dim_tensor {p d1 d2 : Nat} {hp : 1 < p} {C D : RawCoalg p} {hD : 0 < D.dim}
    (hC : IsCoalg hp C) (hDc : IsCoalg hp D)
    (hCeps : HasStdEps hp C) (hDeps : HasStdEps hp D)
    (hE1 : Ext1Dim hp C d1) (hE2 : Ext1Dim hp D d2) :
    Ext1Dim hp (coalgTensor C D hD) (d1 + d2) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have hCD : IsCoalg hp (coalgTensor C D hD) := coalgTensor_isCoalg hC hDc
  have hCDeps : HasStdEps hp (coalgTensor C D hD) := coalgTensor_hasStdEps hCeps hDeps
  obtain ⟨bC, hbC_prim, hbC_ind, hbC_span⟩ := hE1
  obtain ⟨bD, hbD_prim, hbD_ind, hbD_span⟩ := hE2
  let basis : Fin (d1 + d2) → (Fin (coalgTensor C D hD).dim → Fin p) := fun idx m =>
    if hi : idx.val < d1 then
      if pairSnd hD m = D.unitIdx then bC ⟨idx.val, hi⟩ (pairFst m) else fpZero hp0
    else
      if pairFst m = C.unitIdx then bD ⟨idx.val - d1, by omega⟩ (pairSnd hD m) else fpZero hp0
  refine ⟨basis, ?_, ?_, ?_⟩
  · intro idx
    refine ⟨?_, ?_⟩
    · rw [inAug_std_iff hCDeps]
      unfold basis; dsimp only [coalgTensor]
      simp only [pairFst_pairIdx, pairSnd_pairIdx, ↓reduceIte]
      split
      · exact (inAug_std_iff hCeps _).mp (hbC_prim _).1
      · exact (inAug_std_iff hDeps _).mp (hbD_prim _).1
    · intro a b
      unfold cobarD1
      by_cases hab : a = (coalgTensor C D hD).unitIdx ∨ b = (coalgTensor C D hD).unitIdx
      · apply fpSum_eq_zero; intro m; rw [redDelta_std hCD hCDeps, if_pos hab, fpMul_zero]
      · have ha : a ≠ pairIdx C.unitIdx D.unitIdx := fun h => hab (Or.inl h)
        have hb : b ≠ pairIdx C.unitIdx D.unitIdx := fun h => hab (Or.inr h)
        have hsum_eq : fpSum hp0 (fun m => fpMul (basis idx m) (redDelta hp (coalgTensor C D hD) m a b)) =
            fpSum hp0 (fun m => fpMul (basis idx m) ((coalgTensor C D hD).delta m a b)) := by
          apply fpSum_congr; intro m; rw [redDelta_std hCD hCDeps, if_neg hab]
        rw [hsum_eq]
        change fpSum hp0 (fun m : Fin (C.dim * D.dim) =>
          fpMul (basis idx m) (fpMul (C.delta (pairFst m) (pairFst a) (pairFst b))
                                     (D.delta (pairSnd hD m) (pairSnd hD a) (pairSnd hD b)))) = fpZero hp0
        rw [fpSum_pair hp0]
        by_cases hi : idx.val < d1
        · have hinner : ∀ mc, fpSum hp0 (fun md =>
              fpMul (basis idx (pairIdx mc md))
                    (fpMul (C.delta (pairFst (pairIdx mc md)) (pairFst a) (pairFst b))
                           (D.delta (pairSnd hD (pairIdx mc md)) (pairSnd hD a) (pairSnd hD b)))) =
              fpMul (fpMul (bC ⟨idx.val, hi⟩ mc) (C.delta mc (pairFst a) (pairFst b)))
                    (D.delta D.unitIdx (pairSnd hD a) (pairSnd hD b)) := by
            intro mc
            rw [fpSum_single hp0 D.unitIdx]
            · simp only [basis, dif_pos hi, pairFst_pairIdx, pairSnd_pairIdx, ↓reduceIte, fpMul_assoc]
            · intro md hmd
              simp only [basis, dif_pos hi, pairSnd_pairIdx, if_neg hmd, fpZero_mul]
          rw [fpSum_congr hp0 hinner, fpSum_mul_right, hDc.2.1]
          by_cases hDab : pairSnd hD a = D.unitIdx ∧ pairSnd hD b = D.unitIdx
          · rw [if_pos hDab, fpMul_one]
            have ha1 : pairFst a ≠ C.unitIdx := fun h => ha (by rw [← pairIdx_eta hD a, h, hDab.1])
            have hb1 : pairFst b ≠ C.unitIdx := fun h => hb (by rw [← pairIdx_eta hD b, h, hDab.2])
            have hprim := (hbC_prim ⟨idx.val, hi⟩).2 (pairFst a) (pairFst b)
            unfold cobarD1 at hprim
            rw [← hprim]
            apply fpSum_congr; intro mc
            rw [redDelta_std hC hCeps, if_neg (fun h => h.elim ha1 hb1)]
          · rw [if_neg hDab, fpMul_zero]
        · rw [fpSum_single hp0 C.unitIdx]
          · have hinner : fpSum hp0 (fun md =>
                fpMul (basis idx (pairIdx C.unitIdx md))
                      (fpMul (C.delta (pairFst (pairIdx C.unitIdx md)) (pairFst a) (pairFst b))
                             (D.delta (pairSnd hD (pairIdx C.unitIdx md)) (pairSnd hD a) (pairSnd hD b)))) =
                fpMul (C.delta C.unitIdx (pairFst a) (pairFst b))
                      (fpSum hp0 (fun md => fpMul (bD ⟨idx.val - d1, by omega⟩ md) (D.delta md (pairSnd hD a) (pairSnd hD b)))) := by
              rw [← fpSum_mul_left]
              apply fpSum_congr; intro md
              simp only [basis, dif_neg hi, pairFst_pairIdx, pairSnd_pairIdx, ↓reduceIte]
              rw [← fpMul_assoc, fpMul_comm (bD ⟨idx.val - d1, by omega⟩ md), fpMul_assoc]
            rw [hinner, hC.2.1]
            by_cases hCab : pairFst a = C.unitIdx ∧ pairFst b = C.unitIdx
            · rw [if_pos hCab, fpOne_mul]
              have ha2 : pairSnd hD a ≠ D.unitIdx := fun h => ha (by rw [← pairIdx_eta hD a, hCab.1, h])
              have hb2 : pairSnd hD b ≠ D.unitIdx := fun h => hb (by rw [← pairIdx_eta hD b, hCab.2, h])
              have hprim := (hbD_prim ⟨idx.val - d1, by omega⟩).2 (pairSnd hD a) (pairSnd hD b)
              unfold cobarD1 at hprim
              rw [← hprim]
              apply fpSum_congr; intro md
              rw [redDelta_std hDc hDeps, if_neg (fun h => h.elim ha2 hb2)]
            · rw [if_neg hCab, fpZero_mul]
          · intro mc hmc
            apply fpSum_eq_zero; intro md
            simp only [basis, dif_neg hi, pairFst_pairIdx, if_neg hmc, fpZero_mul]
  · intro c hc
    have hC0 : ∀ i : Fin d1, c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d1 d2)⟩ = fpZero hp0 := by
      apply hbC_ind
      intro mc
      have h := hc (pairIdx mc D.unitIdx)
      rw [fpSum_add_idx] at h
      have hsecond : fpSum hp0 (fun j : Fin d2 =>
          fpMul (c ⟨d1 + j.val, Nat.add_lt_add_left j.isLt d1⟩)
                (basis ⟨d1 + j.val, Nat.add_lt_add_left j.isLt d1⟩ (pairIdx mc D.unitIdx))) = fpZero hp0 := by
        apply fpSum_eq_zero; intro j
        simp only [basis, pairFst_pairIdx, pairSnd_pairIdx]
        have hnot : ¬ (d1 + j.val < d1) := by omega
        rw [dif_neg hnot]
        split
        · rw [(inAug_std_iff hDeps _).mp (hbD_prim _).1, fpMul_zero]
        · rw [fpMul_zero]
      rw [hsecond, fpAdd_zero] at h
      rw [← h]
      apply fpSum_congr; intro i
      simp only [basis, dif_pos i.isLt, pairFst_pairIdx, pairSnd_pairIdx, ↓reduceIte]
    have hD0 : ∀ j : Fin d2, c ⟨d1 + j.val, Nat.add_lt_add_left j.isLt d1⟩ = fpZero hp0 := by
      apply hbD_ind
      intro md
      have h := hc (pairIdx C.unitIdx md)
      rw [fpSum_add_idx] at h
      have hfirst : fpSum hp0 (fun i : Fin d1 =>
          fpMul (c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d1 d2)⟩)
                (basis ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d1 d2)⟩ (pairIdx C.unitIdx md))) = fpZero hp0 := by
        apply fpSum_eq_zero; intro i
        rw [hC0 i, fpZero_mul]
      rw [hfirst, fpZero_add] at h
      rw [← h]
      apply fpSum_congr; intro j
      have hnot : ¬ (d1 + j.val < d1) := by omega
      simp only [basis, pairFst_pairIdx, pairSnd_pairIdx, dif_neg hnot, ↓reduceIte]
      have hsub : d1 + j.val - d1 = j.val := by omega
      congr 2; apply Fin.ext; exact hsub.symm
    intro idx
    by_cases hi : idx.val < d1
    · exact hC0 ⟨idx.val, hi⟩
    · have hsub : d1 + (idx.val - d1) = idx.val := by omega
      have h := hD0 ⟨idx.val - d1, by omega⟩
      have heq : (⟨d1 + (idx.val - d1), Nat.add_lt_add_left (by omega : idx.val - d1 < d2) d1⟩ : Fin (d1 + d2)) = idx :=
        Fin.ext hsub
      rw [heq] at h; exact h
  · intro v hv
    have hv_mixed : ∀ (a : Fin C.dim) (b : Fin D.dim), a ≠ C.unitIdx → b ≠ D.unitIdx →
        v (pairIdx a b) = fpZero hp0 := by
      intro a b ha hb
      have h := hv.2 (pairIdx a D.unitIdx) (pairIdx C.unitIdx b)
      unfold cobarD1 at h
      have hne1 : pairIdx a D.unitIdx ≠ pairIdx C.unitIdx D.unitIdx := fun heq => ha (pairIdx_inj heq).1
      have hne2 : pairIdx C.unitIdx b ≠ pairIdx C.unitIdx D.unitIdx := fun heq => hb (pairIdx_inj heq).2
      have hstep : fpSum hp0 (fun m : Fin (C.dim * D.dim) => fpMul (v m) (redDelta hp (coalgTensor C D hD) m (pairIdx a D.unitIdx) (pairIdx C.unitIdx b))) =
          fpSum hp0 (fun m : Fin (C.dim * D.dim) =>
            fpMul (v m) (fpMul (C.delta (pairFst m) a C.unitIdx) (D.delta (pairSnd hD m) D.unitIdx b))) := by
        apply fpSum_congr; intro m
        rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg (fun hor => hor.elim hne1 hne2),
            pairFst_pairIdx, pairFst_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx]
      have h1 := hstep.symm.trans h
      rw [fpSum_pair hp0] at h1
      rw [fpSum_single hp0 a] at h1
      · rw [fpSum_single hp0 b] at h1
        · rw [pairFst_pairIdx, pairSnd_pairIdx, delta_unit_right_std hC hCeps, delta_unit_left_std hDc hDeps,
              if_pos rfl, if_pos rfl, fpMul_one, fpMul_one] at h1
          exact h1
        · intro md hmd
          rw [pairSnd_pairIdx, delta_unit_left_std hDc hDeps, if_neg hmd, fpMul_zero, fpMul_zero]
      · intro mc hmc
        apply fpSum_eq_zero; intro md
        rw [pairFst_pairIdx, delta_unit_right_std hC hCeps, if_neg hmc, fpZero_mul, fpMul_zero]
    let vC : Fin C.dim → Fin p := fun mc => v (pairIdx mc D.unitIdx)
    let vD : Fin D.dim → Fin p := fun md => v (pairIdx C.unitIdx md)
    have hvC_prim : IsPrim hp C vC := by
      refine ⟨?_, ?_⟩
      · rw [inAug_std_iff hCeps]
        exact (inAug_std_iff hCDeps v).mp hv.1
      · intro a b
        by_cases hab : a = C.unitIdx ∨ b = C.unitIdx
        · unfold cobarD1; apply fpSum_eq_zero; intro mc; rw [redDelta_std hC hCeps, if_pos hab, fpMul_zero]
        · have ha : a ≠ C.unitIdx := fun h => hab (Or.inl h)
          have hb : b ≠ C.unitIdx := fun h => hab (Or.inr h)
          have h := hv.2 (pairIdx a D.unitIdx) (pairIdx b D.unitIdx)
          unfold cobarD1 at h ⊢
          have hne1 : pairIdx a D.unitIdx ≠ pairIdx C.unitIdx D.unitIdx := fun heq => ha (pairIdx_inj heq).1
          have hne2 : pairIdx b D.unitIdx ≠ pairIdx C.unitIdx D.unitIdx := fun heq => hb (pairIdx_inj heq).1
          have hstep : fpSum hp0 (fun m : Fin (C.dim * D.dim) => fpMul (v m) (redDelta hp (coalgTensor C D hD) m (pairIdx a D.unitIdx) (pairIdx b D.unitIdx))) =
              fpSum hp0 (fun m : Fin (C.dim * D.dim) =>
                fpMul (v m) (fpMul (C.delta (pairFst m) a b) (D.delta (pairSnd hD m) D.unitIdx D.unitIdx))) := by
            apply fpSum_congr; intro m
            rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg (fun hor => hor.elim hne1 hne2),
                pairFst_pairIdx, pairFst_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx]
          have h1 := hstep.symm.trans h
          rw [fpSum_pair hp0] at h1
          rw [← h1]
          apply fpSum_congr; intro mc
          by_cases hmc : mc = C.unitIdx
          · rw [hmc, redDelta_std hC hCeps, if_neg hab, hC.2.1, if_neg (fun h' => ha h'.1), fpMul_zero]
            symm; apply fpSum_eq_zero; intro md
            rw [pairFst_pairIdx, hC.2.1, if_neg (fun h' => ha h'.1), fpZero_mul, fpMul_zero]
          · rw [fpSum_single hp0 D.unitIdx]
            · rw [pairFst_pairIdx, pairSnd_pairIdx, delta_unit_right_std hDc hDeps, if_pos rfl, fpMul_one,
                  redDelta_std hC hCeps, if_neg hab]
            · intro md hmd
              rw [hv_mixed mc md hmc hmd, fpZero_mul]
    have hvD_prim : IsPrim hp D vD := by
      refine ⟨?_, ?_⟩
      · rw [inAug_std_iff hDeps]
        exact (inAug_std_iff hCDeps v).mp hv.1
      · intro a b
        by_cases hab : a = D.unitIdx ∨ b = D.unitIdx
        · unfold cobarD1; apply fpSum_eq_zero; intro md; rw [redDelta_std hDc hDeps, if_pos hab, fpMul_zero]
        · have ha : a ≠ D.unitIdx := fun h => hab (Or.inl h)
          have hb : b ≠ D.unitIdx := fun h => hab (Or.inr h)
          have h := hv.2 (pairIdx C.unitIdx a) (pairIdx C.unitIdx b)
          unfold cobarD1 at h ⊢
          have hne1 : pairIdx C.unitIdx a ≠ pairIdx C.unitIdx D.unitIdx := fun heq => ha (pairIdx_inj heq).2
          have hne2 : pairIdx C.unitIdx b ≠ pairIdx C.unitIdx D.unitIdx := fun heq => hb (pairIdx_inj heq).2
          have hstep : fpSum hp0 (fun m : Fin (C.dim * D.dim) => fpMul (v m) (redDelta hp (coalgTensor C D hD) m (pairIdx C.unitIdx a) (pairIdx C.unitIdx b))) =
              fpSum hp0 (fun m : Fin (C.dim * D.dim) =>
                fpMul (v m) (fpMul (C.delta (pairFst m) C.unitIdx C.unitIdx) (D.delta (pairSnd hD m) a b))) := by
            apply fpSum_congr; intro m
            rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg (fun hor => hor.elim hne1 hne2),
                pairFst_pairIdx, pairFst_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx]
          have h1 := hstep.symm.trans h
          rw [fpSum_pair hp0] at h1
          rw [fpSum_single hp0 C.unitIdx] at h1
          · rw [← h1]
            apply fpSum_congr; intro md
            rw [pairFst_pairIdx, pairSnd_pairIdx, delta_unit_right_std hC hCeps, if_pos rfl, fpOne_mul,
                redDelta_std hDc hDeps, if_neg hab]
          · intro mc hmc
            apply fpSum_eq_zero; intro md
            by_cases hmd : md = D.unitIdx
            · rw [hmd, pairSnd_pairIdx, hDc.2.1, if_neg (fun h' => ha h'.1), fpMul_zero, fpMul_zero]
            · rw [hv_mixed mc md hmc hmd, fpZero_mul]
    obtain ⟨cC, hcC⟩ := hbC_span vC hvC_prim
    obtain ⟨cD, hcD⟩ := hbD_span vD hvD_prim
    refine ⟨fun idx => if hi : idx.val < d1 then cC ⟨idx.val, hi⟩ else cD ⟨idx.val - d1, by omega⟩, fun m => ?_⟩
    rw [fpSum_add_idx]
    have hm_eta : m = pairIdx (pairFst m) (pairSnd hD m) := (pairIdx_eta hD m).symm
    by_cases h1 : pairFst m = C.unitIdx
    · by_cases h2 : pairSnd hD m = D.unitIdx
      · have hm_u : m = (coalgTensor C D hD).unitIdx := by rw [hm_eta, h1, h2]; rfl
        rw [hm_u, (inAug_std_iff hCDeps v).mp hv.1]
        have hs1 : fpSum hp0 (fun i : Fin d1 =>
            fpMul (if hi : i.val < d1 then cC ⟨i.val, hi⟩ else cD ⟨i.val - d1, by omega⟩)
                  (basis ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d1 d2)⟩ (coalgTensor C D hD).unitIdx)) = fpZero hp0 := by
          apply fpSum_eq_zero; intro i
          simp only [basis, dif_pos i.isLt, coalgTensor, pairFst_pairIdx, pairSnd_pairIdx, ↓reduceIte,
                     (inAug_std_iff hCeps _).mp (hbC_prim _).1, fpMul_zero]
        have hs2 : fpSum hp0 (fun j : Fin d2 =>
            fpMul (if hi : d1 + j.val < d1 then cC ⟨d1 + j.val, hi⟩ else cD ⟨d1 + j.val - d1, by omega⟩)
                  (basis ⟨d1 + j.val, Nat.add_lt_add_left j.isLt d1⟩ (coalgTensor C D hD).unitIdx)) = fpZero hp0 := by
          apply fpSum_eq_zero; intro j
          have hnot : ¬ (d1 + j.val < d1) := by omega
          simp only [basis, dif_neg hnot, coalgTensor, pairFst_pairIdx, pairSnd_pairIdx, ↓reduceIte,
                     (inAug_std_iff hDeps _).mp (hbD_prim _).1, fpMul_zero]
        rw [hs1, hs2, fpAdd_zero]
      · have hs1 : fpSum hp0 (fun i : Fin d1 =>
            fpMul (if hi : i.val < d1 then cC ⟨i.val, hi⟩ else cD ⟨i.val - d1, by omega⟩)
                  (basis ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d1 d2)⟩ m)) = fpZero hp0 := by
          apply fpSum_eq_zero; intro i
          simp only [basis, dif_pos i.isLt, if_neg h2, fpMul_zero]
        rw [hs1, fpZero_add]
        have hv_eq : v m = vD (pairSnd hD m) := congrArg v (hm_eta.trans (by rw [h1]))
        rw [hv_eq, hcD (pairSnd hD m)]
        apply fpSum_congr; intro j
        have hnot : ¬ (d1 + j.val < d1) := by omega
        simp only [basis, dif_neg hnot, if_pos h1]
        have hsub : d1 + j.val - d1 = j.val := by omega
        have hfin : (⟨d1 + j.val - d1, by omega⟩ : Fin d2) = j := Fin.ext hsub
        rw [hfin]
    · by_cases h2 : pairSnd hD m = D.unitIdx
      · have hs2 : fpSum hp0 (fun j : Fin d2 =>
            fpMul (if hi : d1 + j.val < d1 then cC ⟨d1 + j.val, hi⟩ else cD ⟨d1 + j.val - d1, by omega⟩)
                  (basis ⟨d1 + j.val, Nat.add_lt_add_left j.isLt d1⟩ m)) = fpZero hp0 := by
          apply fpSum_eq_zero; intro j
          have hnot : ¬ (d1 + j.val < d1) := by omega
          simp only [basis, dif_neg hnot, if_neg h1, fpMul_zero]
        rw [hs2, fpAdd_zero]
        have hv_eq : v m = vC (pairFst m) := congrArg v (hm_eta.trans (by rw [h2]))
        rw [hv_eq, hcC (pairFst m)]
        apply fpSum_congr; intro i
        simp only [basis, dif_pos i.isLt, if_pos h2]
      · rw [hm_eta, hv_mixed (pairFst m) (pairSnd hD m) h1 h2]
        have hs1 : fpSum hp0 (fun i : Fin d1 =>
            fpMul (if hi : i.val < d1 then cC ⟨i.val, hi⟩ else cD ⟨i.val - d1, by omega⟩)
                  (basis ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d1 d2)⟩ (pairIdx (pairFst m) (pairSnd hD m)))) = fpZero hp0 := by
          apply fpSum_eq_zero; intro i
          simp only [basis, dif_pos i.isLt, pairSnd_pairIdx, if_neg h2, fpMul_zero]
        have hs2 : fpSum hp0 (fun j : Fin d2 =>
            fpMul (if hi : d1 + j.val < d1 then cC ⟨d1 + j.val, hi⟩ else cD ⟨d1 + j.val - d1, by omega⟩)
                  (basis ⟨d1 + j.val, Nat.add_lt_add_left j.isLt d1⟩ (pairIdx (pairFst m) (pairSnd hD m)))) = fpZero hp0 := by
          apply fpSum_eq_zero; intro j
          have hnot : ¬ (d1 + j.val < d1) := by omega
          simp only [basis, dif_neg hnot, pairFst_pairIdx, if_neg h1, fpMul_zero]
        rw [hs1, hs2, fpAdd_zero]

/-! ## Part 2: `Ω_z` Cocycle in `H*(p)`, Kudo Transgression in `B*(p)`, and `Ext²` Lower Bounds -/

private def natOmegaZ (p la lb lc ra rb rc : Nat) : Nat :=
  if lb = 0 ∧ ra = 0 ∧ la = rb ∧ lc + rc + la = p ∧ lc < p ∧ rc < p ∧ la < p then
    (natBinom p lc * natBinom (p - lc) rc) / p
  else 0

private def natOmegaX (p la lb lc ra rb rc : Nat) : Nat :=
  if lb = 0 ∧ lc = 0 ∧ rb = 0 ∧ rc = 0 ∧ 0 < la ∧ la < p ∧ la + ra = p then
    natBinom p la / p
  else 0

private def natOmegaY (p la lb lc ra rb rc : Nat) : Nat :=
  if la = 0 ∧ lc = 0 ∧ ra = 0 ∧ rc = 0 ∧ 0 < lb ∧ lb < p ∧ lb + rb = p then
    natBinom p lb / p
  else 0

private theorem omegaZ_eq_natOmegaZ {p N : Nat} (hp0 : 0 < p) (hN : 0 < N)
    (a b : Fin (N * N * N)) :
    omegaZ p N hp0 hN a b =
    fpOfNat hp0 (natOmegaZ p (monI a).val (monJ hN a).val (monK hN a).val
                             (monI b).val (monJ hN b).val (monK hN b).val) := by
  unfold omegaZ natOmegaZ; dsimp only; split <;> simp [fpOfNat_zero]

private theorem omegaX_eq_natOmegaX {p N : Nat} (hp0 : 0 < p) (hN : 0 < N)
    (a b : Fin (N * N * N)) :
    omegaX p N hp0 hN a b =
    fpOfNat hp0 (natOmegaX p (monI a).val (monJ hN a).val (monK hN a).val
                             (monI b).val (monJ hN b).val (monK hN b).val) := by
  unfold omegaX natOmegaX; dsimp only; split <;> simp [fpOfNat_zero]

private theorem omegaY_eq_natOmegaY {p N : Nat} (hp0 : 0 < p) (hN : 0 < N)
    (a b : Fin (N * N * N)) :
    omegaY p N hp0 hN a b =
    fpOfNat hp0 (natOmegaY p (monI a).val (monJ hN a).val (monK hN a).val
                             (monI b).val (monJ hN b).val (monK hN b).val) := by
  unfold omegaY natOmegaY; dsimp only; split <;> simp [fpOfNat_zero]

private theorem natHeis_z_p_eq {p : Nat} (hp : IsOddPrime p) (la lb lc ra rb rc : Nat)
    (ha : 0 < la ∨ 0 < lb ∨ 0 < lc) (hb : 0 < ra ∨ 0 < rb ∨ 0 < rc) :
    natHeis 0 0 p la lb lc ra rb rc =
    p * natOmegaZ p la lb lc ra rb rc +
    (if la = p ∧ lb = 0 ∧ lc = 0 ∧ ra = 0 ∧ rb = p ∧ rc = 0 then 1 else 0) := by
  unfold natHeis natOmegaZ
  by_cases hlc : lc + rc ≤ p
  · rw [if_pos hlc]; dsimp only
    by_cases hcond : p - lc - rc ≤ la ∧ p - lc - rc ≤ rb ∧ la - (p - lc - rc) + ra = 0 ∧ lb + (rb - (p - lc - rc)) = 0
    · rw [if_pos hcond]
      have hlb : lb = 0 := by omega
      have hra : ra = 0 := by omega
      have hlarb : la = rb := by omega
      have hsum : lc + rc + la = p := by omega
      have hlc_lt : lc < p := by omega
      have hrc_lt : rc < p := by omega
      by_cases hla_lt : la < p
      · have h1 : lb = 0 ∧ ra = 0 ∧ la = rb ∧ lc + rc + la = p ∧ lc < p ∧ rc < p ∧ la < p :=
          ⟨hlb, hra, hlarb, hsum, hlc_lt, hrc_lt, hla_lt⟩
        have h2 : ¬ (la = p ∧ lb = 0 ∧ lc = 0 ∧ ra = 0 ∧ rb = p ∧ rc = 0) := by omega
        rw [if_pos h1, if_neg h2, Nat.add_zero]
        have hsub0 : la - (p - lc - rc) = 0 := by omega
        simp only [hsub0, hlb, natBinom, Nat.one_mul]
        have hdvd : p ∣ natBinom p lc * natBinom (p - lc) rc := by
          by_cases hlc0 : lc = 0
          · rw [hlc0, Nat.sub_zero, natBinom, Nat.one_mul]
            exact natBinom_prime_dvd hp (by omega) hrc_lt
          · exact Nat.dvd_trans (natBinom_prime_dvd hp (by omega) hlc_lt) (Nat.dvd_mul_right _ _)
        exact (Nat.mul_div_cancel' hdvd).symm
      · have hla_eq : la = p := by omega
        have h1 : ¬ (lb = 0 ∧ ra = 0 ∧ la = rb ∧ lc + rc + la = p ∧ lc < p ∧ rc < p ∧ la < p) := by omega
        have h2 : la = p ∧ lb = 0 ∧ lc = 0 ∧ ra = 0 ∧ rb = p ∧ rc = 0 := by omega
        rw [if_neg h1, if_pos h2, Nat.mul_zero, Nat.zero_add]
        have hlc0 : lc = 0 := by omega
        have hrc0 : rc = 0 := by omega
        have hsub0 : la - (p - lc - rc) = 0 := by omega
        rw [hsub0]; simp only [hlb, hlc0, hrc0, natBinom, Nat.mul_one]
    · rw [if_neg hcond]
      have h1 : ¬ (lb = 0 ∧ ra = 0 ∧ la = rb ∧ lc + rc + la = p ∧ lc < p ∧ rc < p ∧ la < p) := by omega
      have h2 : ¬ (la = p ∧ lb = 0 ∧ lc = 0 ∧ ra = 0 ∧ rb = p ∧ rc = 0) := by omega
      rw [if_neg h1, if_neg h2, Nat.mul_zero, Nat.add_zero]
  · rw [if_neg hlc]
    have h1 : ¬ (lb = 0 ∧ ra = 0 ∧ la = rb ∧ lc + rc + la = p ∧ lc < p ∧ rc < p ∧ la < p) := by omega
    have h2 : ¬ (la = p ∧ lb = 0 ∧ lc = 0 ∧ ra = 0 ∧ rb = p ∧ rc = 0) := by omega
    rw [if_neg h1, if_neg h2, Nat.mul_zero, Nat.add_zero]

private theorem natHeis_x_p_eq {p : Nat} (hp : IsOddPrime p) (la lb lc ra rb rc : Nat)
    (ha : 0 < la ∨ 0 < lb ∨ 0 < lc) (hb : 0 < ra ∨ 0 < rb ∨ 0 < rc) :
    natHeis p 0 0 la lb lc ra rb rc = p * natOmegaX p la lb lc ra rb rc := by
  unfold natHeis natOmegaX
  by_cases hlc : lc + rc ≤ 0
  · rw [if_pos hlc]; dsimp only
    by_cases hcond : 0 - lc - rc ≤ la ∧ 0 - lc - rc ≤ rb ∧ la - (0 - lc - rc) + ra = p ∧ lb + (rb - (0 - lc - rc)) = 0
    · rw [if_pos hcond]
      have hlc0 : lc = 0 := by omega
      have hrc0 : rc = 0 := by omega
      have hlb0 : lb = 0 := by omega
      have hrb0 : rb = 0 := by omega
      have hla_pos : 0 < la := by omega
      have hla_lt : la < p := by omega
      have hsum : la + ra = p := by omega
      rw [if_pos ⟨hlb0, hlc0, hrb0, hrc0, hla_pos, hla_lt, hsum⟩]
      have hsub0 : la - (0 - lc - rc) = la := by omega
      rw [hsub0]; simp only [hlb0, hlc0, hrc0, natBinom, Nat.mul_one]
      exact (Nat.mul_div_cancel' (natBinom_prime_dvd hp hla_pos hla_lt)).symm
    · rw [if_neg hcond, if_neg (by omega), Nat.mul_zero]
  · rw [if_neg hlc, if_neg (by omega), Nat.mul_zero]

private theorem natHeis_y_p_eq {p : Nat} (hp : IsOddPrime p) (la lb lc ra rb rc : Nat)
    (ha : 0 < la ∨ 0 < lb ∨ 0 < lc) (hb : 0 < ra ∨ 0 < rb ∨ 0 < rc) :
    natHeis 0 p 0 la lb lc ra rb rc = p * natOmegaY p la lb lc ra rb rc := by
  unfold natHeis natOmegaY
  by_cases hlc : lc + rc ≤ 0
  · rw [if_pos hlc]; dsimp only
    by_cases hcond : 0 - lc - rc ≤ la ∧ 0 - lc - rc ≤ rb ∧ la - (0 - lc - rc) + ra = 0 ∧ lb + (rb - (0 - lc - rc)) = p
    · rw [if_pos hcond]
      have hlc0 : lc = 0 := by omega
      have hrc0 : rc = 0 := by omega
      have hla0 : la = 0 := by omega
      have hra0 : ra = 0 := by omega
      have hlb_pos : 0 < lb := by omega
      have hlb_lt : lb < p := by omega
      have hsum : lb + rb = p := by omega
      rw [if_pos ⟨hla0, hlc0, hra0, hrc0, hlb_pos, hlb_lt, hsum⟩]
      have hsub0 : la - (0 - lc - rc) = 0 := by omega
      rw [hsub0]; simp only [hlc0, hrc0, natBinom, Nat.one_mul, Nat.mul_one]
      exact (Nat.mul_div_cancel' (natBinom_prime_dvd hp hlb_pos hlb_lt)).symm
    · rw [if_neg hcond, if_neg (by omega), Nat.mul_zero]
  · rw [if_neg hlc, if_neg (by omega), Nat.mul_zero]

private theorem natHeis_unit_target_zero (a1 a2 a3 b1 b2 b3 : Nat)
    (ha : 0 < a1 ∨ 0 < a2 ∨ 0 < a3) :
    natHeis 0 0 0 a1 a2 a3 b1 b2 b3 = 0 := by
  unfold natHeis
  by_cases hlc : a3 + b3 ≤ 0
  · rw [if_pos hlc]; dsimp only; rw [if_neg (by omega)]
  · rw [if_neg hlc]

private theorem natSum_extend {M N : Nat} (hMN : M ≤ N) (f : Nat → Nat)
    (hzero : ∀ k, M ≤ k → k < N → f k = 0) :
    natSum N f = natSum M f := by
  induction N with
  | zero =>
    have : M = 0 := by omega
    subst this; rfl
  | succ N ih =>
    by_cases hle : M ≤ N
    · rw [natSum, ih hle (fun k h1 h2 => hzero k h1 (Nat.lt_succ_of_lt h2)),
          hzero N hle (Nat.lt_succ_self N), Nat.add_zero]
    · have : M = N + 1 := by omega
      subst this; rfl

private theorem natHeis_omegaZ_identity {p N : Nat} (hp : IsOddPrime p) (hNp : p ≤ N)
    (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Nat)
    (ha1 : a1 < N) (ha2 : a2 < N) (hb1 : b1 < N) (hb2 : b2 < N) (hc1 : c1 < N) (hc2 : c2 < N)
    (ha : 0 < a1 ∨ 0 < a2 ∨ 0 < a3) (hb : 0 < b1 ∨ 0 < b2 ∨ 0 < b3) (hc : 0 < c1 ∨ 0 < c2 ∨ 0 < c3) :
    natSum N (fun x1 => natSum N (fun x2 => natSum N (fun x3 =>
      natOmegaZ p x1 x2 x3 c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3))) +
    (if c1 = 0 ∧ c2 = p ∧ c3 = 0 then natOmegaX p a1 a2 a3 b1 b2 b3 else 0) =
    natSum N (fun y1 => natSum N (fun y2 => natSum N (fun y3 =>
      natOmegaZ p a1 a2 a3 y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3))) +
    (if a1 = p ∧ a2 = 0 ∧ a3 = 0 then natOmegaY p b1 b2 b3 c1 c2 c3 else 0) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  let B := 2 * N + p + 2
  have hco := natHeis_coassoc (B := B) 0 0 p a1 a2 a3 b1 b2 b3 c1 c2 c3
    (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold natHeisLHS natHeisRHS at hco
  have hL : natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
      natHeis 0 0 p x1 x2 x3 c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3))) =
      p * (natSum N (fun x1 => natSum N (fun x2 => natSum N (fun x3 =>
        natOmegaZ p x1 x2 x3 c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3))) +
        (if c1 = 0 ∧ c2 = p ∧ c3 = 0 then natOmegaX p a1 a2 a3 b1 b2 b3 else 0)) := by
    have hsplit : ∀ x1 x2 x3,
        natHeis 0 0 p x1 x2 x3 c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3 =
        p * (natOmegaZ p x1 x2 x3 c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3) +
        (if x1 = p ∧ x2 = 0 ∧ x3 = 0 ∧ c1 = 0 ∧ c2 = p ∧ c3 = 0 then natHeis p 0 0 a1 a2 a3 b1 b2 b3 else 0) := by
      intro x1 x2 x3
      by_cases hx0 : 0 < x1 ∨ 0 < x2 ∨ 0 < x3
      · rw [natHeis_z_p_eq hp x1 x2 x3 c1 c2 c3 hx0 hc, Nat.add_mul, Nat.mul_assoc]
        congr 1
        split
        · next h =>
          have hx1 : x1 = p := h.1; have hx2 : x2 = 0 := h.2.1; have hx3 : x3 = 0 := h.2.2.1
          rw [Nat.one_mul, hx1, hx2, hx3]
        · rw [Nat.zero_mul]
      · have hx1 : x1 = 0 := by omega
        have hx2 : x2 = 0 := by omega
        have hx3 : x3 = 0 := by omega
        rw [hx1, hx2, hx3, natHeis_unit_target_zero a1 a2 a3 b1 b2 b3 ha, Nat.mul_zero, Nat.mul_zero,
            Nat.mul_zero, if_neg (by omega)]
    have hsum_split : natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
        natHeis 0 0 p x1 x2 x3 c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3))) =
        natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
          p * (natOmegaZ p x1 x2 x3 c1 c2 c3 * natHeis x1 x2 x3 a1 a2 a3 b1 b2 b3)))) +
        natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
          if x1 = p ∧ x2 = 0 ∧ x3 = 0 ∧ c1 = 0 ∧ c2 = p ∧ c3 = 0 then natHeis p 0 0 a1 a2 a3 b1 b2 b3 else 0))) := by
      rw [natSum_congr (fun x1 _ => natSum_congr (fun x2 _ => natSum_congr (fun x3 _ => hsplit x1 x2 x3)))]
      simp only [natSum_add]
    rw [hsum_split, Nat.mul_add]
    congr 1
    · rw [natSum_extend (by omega : N ≤ B)]
      · rw [← natSum_mul_left]; apply natSum_congr; intro x1 _
        rw [natSum_extend (by omega : N ≤ B)]
        · rw [← natSum_mul_left]; apply natSum_congr; intro x2 _
          rw [natSum_extend (by omega : N ≤ B)]
          · rw [← natSum_mul_left]
          · intro x3 hx3 _; unfold natOmegaZ; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]
        · intro x2 hx2 _
          rw [natSum_congr (g := fun _ => 0) (fun x3 _ => by unfold natOmegaZ; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]
      · intro x1 hx1 _
        rw [natSum_congr (g := fun _ => 0) (fun x2 _ => by
          rw [natSum_congr (g := fun _ => 0) (fun x3 _ => by unfold natOmegaZ; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]), natSum_zero]
    · rw [natSum_single (by omega : p < B)]
      · rw [natSum_single (by omega : 0 < B)]
        · rw [natSum_single (by omega : 0 < B)]
          · by_cases hc_eq : c1 = 0 ∧ c2 = p ∧ c3 = 0
            · rw [if_pos ⟨rfl, rfl, rfl, hc_eq⟩, if_pos hc_eq, natHeis_x_p_eq hp a1 a2 a3 b1 b2 b3 ha hb]
            · rw [if_neg (by intro h; exact hc_eq h.2.2.2), if_neg hc_eq, Nat.mul_zero]
          · intro x3 _ hx3; rw [if_neg (by omega)]
        · intro x2 _ hx2
          rw [natSum_congr (g := fun _ => 0) (fun x3 _ => by rw [if_neg (by omega)]), natSum_zero]
      · intro x1 _ hx1
        rw [natSum_congr (g := fun _ => 0) (fun x2 _ => by
          rw [natSum_congr (g := fun _ => 0) (fun x3 _ => by rw [if_neg (by omega)]), natSum_zero]), natSum_zero]
  have hR : natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
      natHeis 0 0 p a1 a2 a3 y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3))) =
      p * (natSum N (fun y1 => natSum N (fun y2 => natSum N (fun y3 =>
        natOmegaZ p a1 a2 a3 y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3))) +
        (if a1 = p ∧ a2 = 0 ∧ a3 = 0 then natOmegaY p b1 b2 b3 c1 c2 c3 else 0)) := by
    have hsplit : ∀ y1 y2 y3,
        natHeis 0 0 p a1 a2 a3 y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3 =
        p * (natOmegaZ p a1 a2 a3 y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3) +
        (if a1 = p ∧ a2 = 0 ∧ a3 = 0 ∧ y1 = 0 ∧ y2 = p ∧ y3 = 0 then natHeis 0 p 0 b1 b2 b3 c1 c2 c3 else 0) := by
      intro y1 y2 y3
      by_cases hy0 : 0 < y1 ∨ 0 < y2 ∨ 0 < y3
      · rw [natHeis_z_p_eq hp a1 a2 a3 y1 y2 y3 ha hy0, Nat.add_mul, Nat.mul_assoc]
        congr 1
        split
        · next h =>
          have hy1 : y1 = 0 := h.2.2.2.1; have hy2 : y2 = p := h.2.2.2.2.1; have hy3 : y3 = 0 := h.2.2.2.2.2
          rw [Nat.one_mul, hy1, hy2, hy3]
        · rw [Nat.zero_mul]
      · have hy1 : y1 = 0 := by omega
        have hy2 : y2 = 0 := by omega
        have hy3 : y3 = 0 := by omega
        rw [hy1, hy2, hy3, natHeis_unit_target_zero b1 b2 b3 c1 c2 c3 hb, Nat.mul_zero, Nat.mul_zero,
            Nat.mul_zero, if_neg (by omega)]
    have hsum_split : natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
        natHeis 0 0 p a1 a2 a3 y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3))) =
        natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
          p * (natOmegaZ p a1 a2 a3 y1 y2 y3 * natHeis y1 y2 y3 b1 b2 b3 c1 c2 c3)))) +
        natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
          if a1 = p ∧ a2 = 0 ∧ a3 = 0 ∧ y1 = 0 ∧ y2 = p ∧ y3 = 0 then natHeis 0 p 0 b1 b2 b3 c1 c2 c3 else 0))) := by
      rw [natSum_congr (fun y1 _ => natSum_congr (fun y2 _ => natSum_congr (fun y3 _ => hsplit y1 y2 y3)))]
      simp only [natSum_add]
    rw [hsum_split, Nat.mul_add]
    congr 1
    · rw [natSum_extend (by omega : N ≤ B)]
      · rw [← natSum_mul_left]; apply natSum_congr; intro y1 _
        rw [natSum_extend (by omega : N ≤ B)]
        · rw [← natSum_mul_left]; apply natSum_congr; intro y2 _
          rw [natSum_extend (by omega : N ≤ B)]
          · rw [← natSum_mul_left]
          · intro y3 hy3 _; unfold natOmegaZ; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]
        · intro y2 hy2 _
          rw [natSum_congr (g := fun _ => 0) (fun y3 _ => by unfold natOmegaZ; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]
      · intro y1 hy1 _
        rw [natSum_congr (g := fun _ => 0) (fun y2 _ => by
          rw [natSum_congr (g := fun _ => 0) (fun y3 _ => by unfold natOmegaZ; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]), natSum_zero]
    · rw [natSum_single (by omega : 0 < B)]
      · rw [natSum_single (by omega : p < B)]
        · rw [natSum_single (by omega : 0 < B)]
          · by_cases ha_eq : a1 = p ∧ a2 = 0 ∧ a3 = 0
            · rw [if_pos ⟨ha_eq.1, ha_eq.2.1, ha_eq.2.2, rfl, rfl, rfl⟩, if_pos ha_eq, natHeis_y_p_eq hp b1 b2 b3 c1 c2 c3 hb hc]
            · rw [if_neg (by intro h; exact ha_eq ⟨h.1, h.2.1, h.2.2.1⟩), if_neg ha_eq, Nat.mul_zero]
          · intro y3 _ hy3; rw [if_neg (by omega)]
        · intro y2 _ hy2
          rw [natSum_congr (g := fun _ => 0) (fun y3 _ => by rw [if_neg (by omega)]), natSum_zero]
      · intro y1 _ hy1
        rw [natSum_congr (g := fun _ => 0) (fun y2 _ => by
          rw [natSum_congr (g := fun _ => 0) (fun y3 _ => by rw [if_neg (by omega)]), natSum_zero]), natSum_zero]
  rw [hL, hR] at hco
  exact Nat.eq_of_mul_eq_mul_left hp0 hco

private theorem omegaZ_inAug2 {p N : Nat} (hp : IsOddPrime p) (hN : 0 < N) :
    InAug2 (Nat.lt_of_lt_of_le (by decide) hp.1)
      (heisenbergCoalg p N (Nat.lt_of_lt_of_le (by decide) hp.1) hN)
      (omegaZ p N (Nat.lt_of_lt_of_le (by decide) hp.1) hN) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  refine (inAug2_std_iff (heisenbergCoalg_hasStdEps hp1 hN) (fun a b => omegaZ p N hp0 hN a b)).mpr ⟨?_, ?_⟩
  · intro b
    unfold omegaZ heisenbergCoalg; dsimp only
    rw [monI_monIdx, monJ_monIdx, monK_monIdx]; dsimp only
    rw [if_neg (by omega)]
  · intro a
    unfold omegaZ heisenbergCoalg; dsimp only
    rw [monI_monIdx, monJ_monIdx, monK_monIdx]; dsimp only
    rw [if_neg (by omega)]

private theorem omegaX_inAug2 {p N : Nat} (hp : IsOddPrime p) (hN : 0 < N) :
    InAug2 (Nat.lt_of_lt_of_le (by decide) hp.1)
      (heisenbergCoalg p N (Nat.lt_of_lt_of_le (by decide) hp.1) hN)
      (omegaX p N (Nat.lt_of_lt_of_le (by decide) hp.1) hN) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  refine (inAug2_std_iff (heisenbergCoalg_hasStdEps hp1 hN) (fun a b => omegaX p N hp0 hN a b)).mpr ⟨?_, ?_⟩
  · intro b
    unfold omegaX heisenbergCoalg; dsimp only
    rw [monI_monIdx, monJ_monIdx, monK_monIdx]; dsimp only
    rw [if_neg (by omega)]
  · intro a
    unfold omegaX heisenbergCoalg; dsimp only
    rw [monI_monIdx, monJ_monIdx, monK_monIdx]; dsimp only
    rw [if_neg (by omega)]

private theorem omegaY_inAug2 {p N : Nat} (hp : IsOddPrime p) (hN : 0 < N) :
    InAug2 (Nat.lt_of_lt_of_le (by decide) hp.1)
      (heisenbergCoalg p N (Nat.lt_of_lt_of_le (by decide) hp.1) hN)
      (omegaY p N (Nat.lt_of_lt_of_le (by decide) hp.1) hN) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  refine (inAug2_std_iff (heisenbergCoalg_hasStdEps hp1 hN) (fun a b => omegaY p N hp0 hN a b)).mpr ⟨?_, ?_⟩
  · intro b
    unfold omegaY heisenbergCoalg; dsimp only
    rw [monI_monIdx, monJ_monIdx, monK_monIdx]; dsimp only
    rw [if_neg (by omega)]
  · intro a
    unfold omegaY heisenbergCoalg; dsimp only
    rw [monI_monIdx, monJ_monIdx, monK_monIdx]; dsimp only
    rw [if_neg (by omega)]

private theorem monIdx_ne_unit_iff {N : Nat} (hN : 0 < N) (a : Fin (N * N * N)) :
    a ≠ monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ ↔ 0 < (monI a).val ∨ 0 < (monJ hN a).val ∨ 0 < (monK hN a).val := by
  constructor
  · intro hne
    by_cases h1 : 0 < (monI a).val
    · exact Or.inl h1
    · by_cases h2 : 0 < (monJ hN a).val
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : 0 < (monK hN a).val
        · exact Or.inr (Or.inr h3)
        · exfalso; apply hne
          rw [← monIdx_eta hN a]
          congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
  · intro hpos heq
    rw [heq, monI_monIdx, monJ_monIdx, monK_monIdx] at hpos
    dsimp only at hpos; omega

private theorem redDelta_heis_fin {p N : Nat} (hp : 1 < p) (hN : 0 < N) (hpow : IsPPowerLike p N)
    (m a b : Fin (N * N * N)) :
    redDelta hp (heisenbergCoalg p N hp hN) m a b =
    if a = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ ∨ b = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩
    then fpZero (Nat.lt_trans Nat.zero_lt_one hp)
    else fpOfNat (Nat.lt_trans Nat.zero_lt_one hp)
      (natHeis (monI m).val (monJ hN m).val (monK hN m).val
               (monI a).val (monJ hN a).val (monK hN a).val
               (monI b).val (monJ hN b).val (monK hN b).val) :=
  redDelta_heis_nat hp hN hpow m a b

private theorem omegaZ_HStar_cocycle (p : Nat) (hp : IsOddPrime p) :
    IsCobar2Cocycle (Nat.lt_of_lt_of_le (by decide) hp.1) (HStar p hp)
      (omegaZ p p (Nat.lt_of_lt_of_le (by decide) hp.1) (Nat.lt_of_lt_of_le (by decide) hp.1)) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hpow := isPPowerLike_prime hp
  unfold HStar
  refine ⟨omegaZ_inAug2 hp hp0, fun (a b c : Fin (p * p * p)) => ?_⟩
  have haug : (∀ b : Fin (p * p * p), omegaZ p p hp0 hp0 (monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩) b = fpZero hp0) ∧ (∀ a : Fin (p * p * p), omegaZ p p hp0 hp0 a (monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩) = fpZero hp0) := (inAug2_std_iff (heisenbergCoalg_hasStdEps hp1 hp0) (fun a b => omegaZ p p hp0 hp0 a b)).mp (omegaZ_inAug2 hp hp0)
  by_cases habc : a = monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ ∨ b = monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ ∨ c = monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩
  · unfold cobarD2
    have hL : fpSum hp0 (fun x => fpMul (omegaZ p p hp0 hp0 x c) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) x a b)) = fpZero hp0 := by
      apply fpSum_eq_zero; intro x
      rcases habc with ha | hb | hc
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inl ha), fpMul_zero]
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inr hb), fpMul_zero]
      · rw [hc, haug.2 x, fpZero_mul]
    have hR : fpSum hp0 (fun y => fpMul (omegaZ p p hp0 hp0 a y) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) y b c)) = fpZero hp0 := by
      apply fpSum_eq_zero; intro y
      rcases habc with ha | hb | hc
      · rw [ha, haug.1 y, fpZero_mul]
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inl hb), fpMul_zero]
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inr hc), fpMul_zero]
    exact (congrArg₂ fpSub hL hR).trans (fpSub_self hp0 (fpZero hp0))
  · have ha : a ≠ monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ := fun h => habc (Or.inl h)
    have hb : b ≠ monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ := fun h => habc (Or.inr (Or.inl h))
    have hc : c ≠ monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ := fun h => habc (Or.inr (Or.inr h))
    have ha' := (monIdx_ne_unit_iff hp0 a).mp ha
    have hb' := (monIdx_ne_unit_iff hp0 b).mp hb
    have hc' := (monIdx_ne_unit_iff hp0 c).mp hc
    have hid := natHeis_omegaZ_identity hp (Nat.le_refl p)
      (monI a).val (monJ hp0 a).val (monK hp0 a).val
      (monI b).val (monJ hp0 b).val (monK hp0 b).val
      (monI c).val (monJ hp0 c).val (monK hp0 c).val
      (monI a).isLt (monJ hp0 a).isLt (monI b).isLt (monJ hp0 b).isLt (monI c).isLt (monJ hp0 c).isLt
      ha' hb' hc'
    have hc_not : ¬ ((monI c).val = 0 ∧ (monJ hp0 c).val = p ∧ (monK hp0 c).val = 0) := by
      have := (monJ hp0 c).isLt; omega
    have ha_not : ¬ ((monI a).val = p ∧ (monJ hp0 a).val = 0 ∧ (monK hp0 a).val = 0) := by
      have := (monI a).isLt; omega
    rw [if_neg hc_not, if_neg ha_not, Nat.add_zero, Nat.add_zero] at hid
    unfold cobarD2
    have hL : fpSum hp0 (fun x => fpMul (omegaZ p p hp0 hp0 x c) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) x a b)) =
        fpOfNat hp0 (natSum p (fun x1 => natSum p (fun x2 => natSum p (fun x3 =>
          natOmegaZ p x1 x2 x3 (monI c).val (monJ hp0 c).val (monK hp0 c).val *
          natHeis x1 x2 x3 (monI a).val (monJ hp0 a).val (monK hp0 a).val (monI b).val (monJ hp0 b).val (monK hp0 b).val)))) := by
      rw [← fpSum_triple_ofNat hp0 hp0]
      apply fpSum_congr; intro x
      rw [omegaZ_eq_natOmegaZ, redDelta_heis_fin hp1 hp0 hpow, if_neg (fun h => h.elim ha hb), fpOfNat_mul]
    have hR : fpSum hp0 (fun y => fpMul (omegaZ p p hp0 hp0 a y) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) y b c)) =
        fpOfNat hp0 (natSum p (fun y1 => natSum p (fun y2 => natSum p (fun y3 =>
          natOmegaZ p (monI a).val (monJ hp0 a).val (monK hp0 a).val y1 y2 y3 *
          natHeis y1 y2 y3 (monI b).val (monJ hp0 b).val (monK hp0 b).val (monI c).val (monJ hp0 c).val (monK hp0 c).val)))) := by
      rw [← fpSum_triple_ofNat hp0 hp0]
      apply fpSum_congr; intro y
      rw [omegaZ_eq_natOmegaZ, redDelta_heis_fin hp1 hp0 hpow, if_neg (fun h => h.elim hb hc), fpOfNat_mul]
    exact (congrArg₂ fpSub hL hR).trans (by rw [hid, fpSub_self hp0])

private theorem omegaZ_BStar_kudo (p : Nat) (hp : IsOddPrime p) :
    let hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    let hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    let hN : 0 < p * p := Nat.mul_pos hp0 hp0
    ∀ a b c : Fin (p * p * (p * p) * (p * p)), cobarD2 hp1 (BStar p hp) (omegaZ p (p * p) hp0 hN) a b c = kudoTarget p hp a b c := by
  intro hp0 hp1 hN a b c
  have hpow := isPPowerLike_sq hp
  have hNp : p ≤ p * p := by
    calc p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * p := Nat.mul_le_mul_left p (Nat.le_of_lt hp1)
  have hplt : p < p * p := by
    calc p = p * 1 := (Nat.mul_one p).symm
      _ < p * p := Nat.mul_lt_mul_of_pos_left hp1 hp0
  unfold BStar
  have haug : (∀ b : Fin (p * p * (p * p) * (p * p)), omegaZ p (p * p) hp0 hN (monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩) b = fpZero hp0) ∧ (∀ a : Fin (p * p * (p * p) * (p * p)), omegaZ p (p * p) hp0 hN a (monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩) = fpZero hp0) := (inAug2_std_iff (heisenbergCoalg_hasStdEps hp1 hN) (fun a b => omegaZ p (p * p) hp0 hN a b)).mp (omegaZ_inAug2 hp hN)
  have haugX : (∀ b : Fin (p * p * (p * p) * (p * p)), omegaX p (p * p) hp0 hN (monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩) b = fpZero hp0) ∧ (∀ a : Fin (p * p * (p * p) * (p * p)), omegaX p (p * p) hp0 hN a (monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩) = fpZero hp0) := (inAug2_std_iff (heisenbergCoalg_hasStdEps hp1 hN) (fun a b => omegaX p (p * p) hp0 hN a b)).mp (omegaX_inAug2 hp hN)
  have haugY : (∀ b : Fin (p * p * (p * p) * (p * p)), omegaY p (p * p) hp0 hN (monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩) b = fpZero hp0) ∧ (∀ a : Fin (p * p * (p * p) * (p * p)), omegaY p (p * p) hp0 hN a (monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩) = fpZero hp0) := (inAug2_std_iff (heisenbergCoalg_hasStdEps hp1 hN) (fun a b => omegaY p (p * p) hp0 hN a b)).mp (omegaY_inAug2 hp hN)
  by_cases habc : a = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ ∨
                  b = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ ∨
                  c = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩
  · unfold cobarD2 kudoTarget
    have hL : fpSum hp0 (fun x => fpMul (omegaZ p (p * p) hp0 hN x c) (redDelta hp1 (heisenbergCoalg p (p * p) hp1 hN) x a b)) = fpZero hp0 := by
      apply fpSum_eq_zero; intro x
      rcases habc with ha | hb | hc
      · rw [redDelta_heis_fin hp1 hN hpow, if_pos (Or.inl ha), fpMul_zero]
      · rw [redDelta_heis_fin hp1 hN hpow, if_pos (Or.inr hb), fpMul_zero]
      · rw [hc, haug.2 x, fpZero_mul]
    have hR : fpSum hp0 (fun y => fpMul (omegaZ p (p * p) hp0 hN a y) (redDelta hp1 (heisenbergCoalg p (p * p) hp1 hN) y b c)) = fpZero hp0 := by
      apply fpSum_eq_zero; intro y
      rcases habc with ha | hb | hc
      · rw [ha, haug.1 y, fpZero_mul]
      · rw [redDelta_heis_fin hp1 hN hpow, if_pos (Or.inl hb), fpMul_zero]
      · rw [redDelta_heis_fin hp1 hN hpow, if_pos (Or.inr hc), fpMul_zero]
    have hk1 : (if a = monIdx ⟨p, hplt⟩ ⟨0, hN⟩ ⟨0, hN⟩ then omegaY p (p * p) hp0 hN b c else fpZero hp0) = fpZero hp0 := by
      rcases habc with ha | hb | hc
      · rw [if_neg (by rw [ha]; exact Ne.symm (monIdx_ne_unit_of_i hp0))]
      · split
        · rw [hb]; exact haugY.1 c
        · rfl
      · split
        · rw [hc]; exact haugY.2 b
        · rfl
    have hk2 : (if c = monIdx ⟨0, hN⟩ ⟨p, hplt⟩ ⟨0, hN⟩ then omegaX p (p * p) hp0 hN a b else fpZero hp0) = fpZero hp0 := by
      rcases habc with ha | hb | hc
      · split
        · rw [ha]; exact haugX.1 b
        · rfl
      · split
        · rw [hb]; exact haugX.2 a
        · rfl
      · rw [if_neg (by rw [hc]; exact Ne.symm (monIdx_ne_unit_of_j hp0))]
    exact (congrArg₂ fpSub hL hR).trans (congrArg₂ fpSub hk1 hk2).symm
  · have ha : a ≠ monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ := fun h => habc (Or.inl h)
    have hb : b ≠ monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ := fun h => habc (Or.inr (Or.inl h))
    have hc : c ≠ monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ := fun h => habc (Or.inr (Or.inr h))
    have ha' := (monIdx_ne_unit_iff hN a).mp ha
    have hb' := (monIdx_ne_unit_iff hN b).mp hb
    have hc' := (monIdx_ne_unit_iff hN c).mp hc
    have hid := natHeis_omegaZ_identity hp hNp
      (monI a).val (monJ hN a).val (monK hN a).val
      (monI b).val (monJ hN b).val (monK hN b).val
      (monI c).val (monJ hN c).val (monK hN c).val
      (monI a).isLt (monJ hN a).isLt (monI b).isLt (monJ hN b).isLt (monI c).isLt (monJ hN c).isLt
      ha' hb' hc'
    unfold cobarD2 kudoTarget
    have hL : fpSum hp0 (fun x => fpMul (omegaZ p (p * p) hp0 hN x c) (redDelta hp1 (heisenbergCoalg p (p * p) hp1 hN) x a b)) =
        fpOfNat hp0 (natSum (p * p) (fun x1 => natSum (p * p) (fun x2 => natSum (p * p) (fun x3 =>
          natOmegaZ p x1 x2 x3 (monI c).val (monJ hN c).val (monK hN c).val *
          natHeis x1 x2 x3 (monI a).val (monJ hN a).val (monK hN a).val (monI b).val (monJ hN b).val (monK hN b).val)))) := by
      rw [← fpSum_triple_ofNat hp0 hN]
      apply fpSum_congr; intro x
      rw [omegaZ_eq_natOmegaZ, redDelta_heis_fin hp1 hN hpow, if_neg (fun h => h.elim ha hb), fpOfNat_mul]
    have hR : fpSum hp0 (fun y => fpMul (omegaZ p (p * p) hp0 hN a y) (redDelta hp1 (heisenbergCoalg p (p * p) hp1 hN) y b c)) =
        fpOfNat hp0 (natSum (p * p) (fun y1 => natSum (p * p) (fun y2 => natSum (p * p) (fun y3 =>
          natOmegaZ p (monI a).val (monJ hN a).val (monK hN a).val y1 y2 y3 *
          natHeis y1 y2 y3 (monI b).val (monJ hN b).val (monK hN b).val (monI c).val (monJ hN c).val (monK hN c).val)))) := by
      rw [← fpSum_triple_ofNat hp0 hN]
      apply fpSum_congr; intro y
      rw [omegaZ_eq_natOmegaZ, redDelta_heis_fin hp1 hN hpow, if_neg (fun h => h.elim hb hc), fpOfNat_mul]
    have hxp_iff : a = monIdx ⟨p, hplt⟩ ⟨0, hN⟩ ⟨0, hN⟩ ↔
        (monI a).val = p ∧ (monJ hN a).val = 0 ∧ (monK hN a).val = 0 := by
      constructor
      · intro h; rw [h, monI_monIdx, monJ_monIdx, monK_monIdx]; exact ⟨rfl, rfl, rfl⟩
      · intro ⟨h1, h2, h3⟩; rw [← monIdx_eta hN a]; congr 1 <;> apply Fin.ext <;> assumption
    have hyp_iff : c = monIdx ⟨0, hN⟩ ⟨p, hplt⟩ ⟨0, hN⟩ ↔
        (monI c).val = 0 ∧ (monJ hN c).val = p ∧ (monK hN c).val = 0 := by
      constructor
      · intro h; rw [h, monI_monIdx, monJ_monIdx, monK_monIdx]; exact ⟨rfl, rfl, rfl⟩
      · intro ⟨h1, h2, h3⟩; rw [← monIdx_eta hN c]; congr 1 <;> apply Fin.ext <;> assumption
    have hk1 : (if a = monIdx ⟨p, hplt⟩ ⟨0, hN⟩ ⟨0, hN⟩ then omegaY p (p * p) hp0 hN b c else fpZero hp0) =
        fpOfNat hp0 (if (monI a).val = p ∧ (monJ hN a).val = 0 ∧ (monK hN a).val = 0
          then natOmegaY p (monI b).val (monJ hN b).val (monK hN b).val (monI c).val (monJ hN c).val (monK hN c).val else 0) := by
      by_cases h : a = monIdx ⟨p, hplt⟩ ⟨0, hN⟩ ⟨0, hN⟩
      · rw [if_pos h, if_pos (hxp_iff.mp h), omegaY_eq_natOmegaY]
      · rw [if_neg h, if_neg (fun h' => h (hxp_iff.mpr h')), fpOfNat_zero]
    have hk2 : (if c = monIdx ⟨0, hN⟩ ⟨p, hplt⟩ ⟨0, hN⟩ then omegaX p (p * p) hp0 hN a b else fpZero hp0) =
        fpOfNat hp0 (if (monI c).val = 0 ∧ (monJ hN c).val = p ∧ (monK hN c).val = 0
          then natOmegaX p (monI a).val (monJ hN a).val (monK hN a).val (monI b).val (monJ hN b).val (monK hN b).val else 0) := by
      by_cases h : c = monIdx ⟨0, hN⟩ ⟨p, hplt⟩ ⟨0, hN⟩
      · rw [if_pos h, if_pos (hyp_iff.mp h), omegaX_eq_natOmegaX]
      · rw [if_neg h, if_neg (fun h' => h (hyp_iff.mpr h')), fpOfNat_zero]
    have hadd := congrArg (fpOfNat hp0) hid
    rw [fpOfNat_add, fpOfNat_add] at hadd
    -- From L + K2 = R + K1, deduce L - R = K1 - K2
    have hsub_eq : ∀ u v w t : Fin p, fpAdd u w = fpAdd v t → fpSub u v = fpSub t w := by
      intro u v w t heq
      have h1 : fpAdd (fpSub u v) (fpAdd v w) = fpAdd (fpSub t w) (fpAdd v w) := by
        unfold fpSub
        calc fpAdd (fpAdd u (fpNeg v)) (fpAdd v w)
            = fpAdd u (fpAdd (fpAdd (fpNeg v) v) w) := by rw [fpAdd_assoc, fpAdd_assoc]
          _ = fpAdd u w := by rw [fpAdd_comm (fpNeg v) v, fpAdd_neg hp0, fpZero_add]
          _ = fpAdd v t := heq
          _ = fpAdd v (fpAdd t (fpAdd (fpNeg w) w)) := by rw [fpAdd_comm (fpNeg w) w, fpAdd_neg hp0, fpAdd_zero]
          _ = fpAdd (fpAdd t (fpNeg w)) (fpAdd v w) := by
              rw [fpAdd_comm v _, fpAdd_assoc, fpAdd_assoc, ← fpAdd_assoc]; congr 1; exact fpAdd_comm w v
      calc fpSub u v
          = fpAdd (fpSub u v) (fpZero hp0) := (fpAdd_zero hp0 _).symm
        _ = fpAdd (fpAdd (fpSub u v) (fpAdd v w)) (fpNeg (fpAdd v w)) := by
            rw [fpAdd_assoc, fpAdd_neg hp0]
        _ = fpAdd (fpAdd (fpSub t w) (fpAdd v w)) (fpNeg (fpAdd v w)) := by rw [h1]
        _ = fpSub t w := by rw [fpAdd_assoc, fpAdd_neg hp0, fpAdd_zero]
    exact (congrArg₂ fpSub hL hR).trans ((hsub_eq _ _ _ _ hadd).trans (congrArg₂ fpSub hk1 hk2).symm)

private theorem omegaZ_BStar_not_cocycle (p : Nat) (hp : IsOddPrime p) :
    let hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    let hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    let hN : 0 < p * p := Nat.mul_pos hp0 hp0
    ¬ IsCobar2Cocycle hp1 (BStar p hp) (omegaZ p (p * p) hp0 hN) := by
  intro hp0 hp1 hN hcoc
  have hplt : p < p * p := by
    calc p = p * 1 := (Nat.mul_one p).symm
      _ < p * p := Nat.mul_lt_mul_of_pos_left hp1 hp0
  have hN1 : 1 < p * p := Nat.lt_trans hp1 hplt
  have hpm1 : p - 1 < p * p := Nat.lt_trans (by omega) hplt
  let a : Fin (p * p * (p * p) * (p * p)) := monIdx ⟨p, hplt⟩ ⟨0, hN⟩ ⟨0, hN⟩
  let b : Fin (p * p * (p * p) * (p * p)) := monIdx ⟨0, hN⟩ ⟨1, hN1⟩ ⟨0, hN⟩
  let c : Fin (p * p * (p * p) * (p * p)) := monIdx ⟨0, hN⟩ ⟨p - 1, hpm1⟩ ⟨0, hN⟩
  have h0 := hcoc.2 a b c
  rw [omegaZ_BStar_kudo p hp a b c] at h0
  unfold kudoTarget at h0; dsimp only at h0
  have hne : c ≠ monIdx ⟨0, hN⟩ ⟨p, hplt⟩ ⟨0, hN⟩ := by
    intro h; have := congrArg Fin.val (monIdx_inj h).2.1; dsimp only at this; omega
  rw [if_pos rfl, if_neg hne, fpSub_zero, omegaY_eq_natOmegaY] at h0
  unfold natOmegaY at h0
  rw [monI_monIdx, monJ_monIdx, monK_monIdx, monI_monIdx, monJ_monIdx, monK_monIdx] at h0
  dsimp only at h0
  rw [if_pos ⟨rfl, rfl, rfl, rfl, Nat.zero_lt_one, hp1, by omega⟩, natBinom_one, Nat.div_self hp0,
      fpOfNat_one hp1] at h0
  have hval := congrArg Fin.val h0
  simp only [fpOne, fpZero] at hval
  omega

private theorem omegaX_HStar_cocycle (p : Nat) (hp : IsOddPrime p) :
    IsCobar2Cocycle (Nat.lt_of_lt_of_le (by decide) hp.1) (HStar p hp)
      (omegaX p p (Nat.lt_of_lt_of_le (by decide) hp.1) (Nat.lt_of_lt_of_le (by decide) hp.1)) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hpow := isPPowerLike_prime hp
  unfold HStar
  refine ⟨omegaX_inAug2 hp hp0, fun (a b c : Fin (p * p * p)) => ?_⟩
  have haug : (∀ b : Fin (p * p * p), omegaX p p hp0 hp0 (monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩) b = fpZero hp0) ∧
              (∀ a : Fin (p * p * p), omegaX p p hp0 hp0 a (monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩) = fpZero hp0) :=
    (inAug2_std_iff (heisenbergCoalg_hasStdEps hp1 hp0) (fun a b => omegaX p p hp0 hp0 a b)).mp (omegaX_inAug2 hp hp0)
  by_cases habc : a = monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ ∨ b = monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ ∨ c = monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩
  · unfold cobarD2
    have hL : fpSum hp0 (fun x => fpMul (omegaX p p hp0 hp0 x c) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) x a b)) = fpZero hp0 := by
      apply fpSum_eq_zero; intro x
      rcases habc with ha | hb | hc
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inl ha), fpMul_zero]
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inr hb), fpMul_zero]
      · rw [hc, haug.2 x, fpZero_mul]
    have hR : fpSum hp0 (fun y => fpMul (omegaX p p hp0 hp0 a y) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) y b c)) = fpZero hp0 := by
      apply fpSum_eq_zero; intro y
      rcases habc with ha | hb | hc
      · rw [ha, haug.1 y, fpZero_mul]
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inl hb), fpMul_zero]
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inr hc), fpMul_zero]
    exact (congrArg₂ fpSub hL hR).trans (fpSub_self hp0 (fpZero hp0))
  · have ha : a ≠ monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ := fun h => habc (Or.inl h)
    have hb : b ≠ monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ := fun h => habc (Or.inr (Or.inl h))
    have hc : c ≠ monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ := fun h => habc (Or.inr (Or.inr h))
    have ha' := (monIdx_ne_unit_iff hp0 a).mp ha
    have hb' := (monIdx_ne_unit_iff hp0 b).mp hb
    have hc' := (monIdx_ne_unit_iff hp0 c).mp hc
    let B := 2 * p + 2
    have hco := natHeis_coassoc (B := B) p 0 0
      (monI a).val (monJ hp0 a).val (monK hp0 a).val
      (monI b).val (monJ hp0 b).val (monK hp0 b).val
      (monI c).val (monJ hp0 c).val (monK hp0 c).val
      (by have := (monI a).isLt; have := (monI b).isLt; omega)
      (by have := (monJ hp0 a).isLt; have := (monJ hp0 b).isLt; omega)
      (by have := (monI b).isLt; have := (monI c).isLt; omega)
      (by have := (monJ hp0 b).isLt; have := (monJ hp0 c).isLt; omega)
      (by omega)
    unfold natHeisLHS natHeisRHS at hco
    have hLnat : natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
        natHeis p 0 0 x1 x2 x3 (monI c).val (monJ hp0 c).val (monK hp0 c).val *
        natHeis x1 x2 x3 (monI a).val (monJ hp0 a).val (monK hp0 a).val (monI b).val (monJ hp0 b).val (monK hp0 b).val))) =
        p * natSum p (fun x1 => natSum p (fun x2 => natSum p (fun x3 =>
          natOmegaX p x1 x2 x3 (monI c).val (monJ hp0 c).val (monK hp0 c).val *
          natHeis x1 x2 x3 (monI a).val (monJ hp0 a).val (monK hp0 a).val (monI b).val (monJ hp0 b).val (monK hp0 b).val))) := by
      have hterm : ∀ x1 x2 x3,
          natHeis p 0 0 x1 x2 x3 (monI c).val (monJ hp0 c).val (monK hp0 c).val *
          natHeis x1 x2 x3 (monI a).val (monJ hp0 a).val (monK hp0 a).val (monI b).val (monJ hp0 b).val (monK hp0 b).val =
          p * (natOmegaX p x1 x2 x3 (monI c).val (monJ hp0 c).val (monK hp0 c).val *
               natHeis x1 x2 x3 (monI a).val (monJ hp0 a).val (monK hp0 a).val (monI b).val (monJ hp0 b).val (monK hp0 b).val) := by
        intro x1 x2 x3
        by_cases hx0 : 0 < x1 ∨ 0 < x2 ∨ 0 < x3
        · rw [natHeis_x_p_eq hp x1 x2 x3 _ _ _ hx0 hc', Nat.mul_assoc]
        · have hx1 : x1 = 0 := by omega
          have hx2 : x2 = 0 := by omega
          have hx3 : x3 = 0 := by omega
          rw [hx1, hx2, hx3, natHeis_unit_target_zero _ _ _ _ _ _ ha', Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
      rw [natSum_congr (fun x1 _ => natSum_congr (fun x2 _ => natSum_congr (fun x3 _ => hterm x1 x2 x3)))]
      rw [natSum_extend (by omega : p ≤ B)]
      · rw [← natSum_mul_left]; apply natSum_congr; intro x1 _
        rw [natSum_extend (by omega : p ≤ B)]
        · rw [← natSum_mul_left]; apply natSum_congr; intro x2 _
          rw [natSum_extend (by omega : p ≤ B)]
          · rw [← natSum_mul_left]
          · intro x3 hx3 _; unfold natOmegaX; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]
        · intro x2 hx2 _
          rw [natSum_congr (g := fun _ => 0) (fun x3 _ => by unfold natOmegaX; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]
      · intro x1 hx1 _
        rw [natSum_congr (g := fun _ => 0) (fun x2 _ => by
          rw [natSum_congr (g := fun _ => 0) (fun x3 _ => by unfold natOmegaX; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]), natSum_zero]
    have hRnat : natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
        natHeis p 0 0 (monI a).val (monJ hp0 a).val (monK hp0 a).val y1 y2 y3 *
        natHeis y1 y2 y3 (monI b).val (monJ hp0 b).val (monK hp0 b).val (monI c).val (monJ hp0 c).val (monK hp0 c).val))) =
        p * natSum p (fun y1 => natSum p (fun y2 => natSum p (fun y3 =>
          natOmegaX p (monI a).val (monJ hp0 a).val (monK hp0 a).val y1 y2 y3 *
          natHeis y1 y2 y3 (monI b).val (monJ hp0 b).val (monK hp0 b).val (monI c).val (monJ hp0 c).val (monK hp0 c).val))) := by
      have hterm : ∀ y1 y2 y3,
          natHeis p 0 0 (monI a).val (monJ hp0 a).val (monK hp0 a).val y1 y2 y3 *
          natHeis y1 y2 y3 (monI b).val (monJ hp0 b).val (monK hp0 b).val (monI c).val (monJ hp0 c).val (monK hp0 c).val =
          p * (natOmegaX p (monI a).val (monJ hp0 a).val (monK hp0 a).val y1 y2 y3 *
               natHeis y1 y2 y3 (monI b).val (monJ hp0 b).val (monK hp0 b).val (monI c).val (monJ hp0 c).val (monK hp0 c).val) := by
        intro y1 y2 y3
        by_cases hy0 : 0 < y1 ∨ 0 < y2 ∨ 0 < y3
        · rw [natHeis_x_p_eq hp _ _ _ y1 y2 y3 ha' hy0, Nat.mul_assoc]
        · have hy1 : y1 = 0 := by omega
          have hy2 : y2 = 0 := by omega
          have hy3 : y3 = 0 := by omega
          rw [hy1, hy2, hy3, natHeis_unit_target_zero _ _ _ _ _ _ hb', Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
      rw [natSum_congr (fun y1 _ => natSum_congr (fun y2 _ => natSum_congr (fun y3 _ => hterm y1 y2 y3)))]
      rw [natSum_extend (by omega : p ≤ B)]
      · rw [← natSum_mul_left]; apply natSum_congr; intro y1 _
        rw [natSum_extend (by omega : p ≤ B)]
        · rw [← natSum_mul_left]; apply natSum_congr; intro y2 _
          rw [natSum_extend (by omega : p ≤ B)]
          · rw [← natSum_mul_left]
          · intro y3 hy3 _; unfold natOmegaX; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]
        · intro y2 hy2 _
          rw [natSum_congr (g := fun _ => 0) (fun y3 _ => by unfold natOmegaX; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]
      · intro y1 hy1 _
        rw [natSum_congr (g := fun _ => 0) (fun y2 _ => by
          rw [natSum_congr (g := fun _ => 0) (fun y3 _ => by unfold natOmegaX; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]), natSum_zero]
    rw [hLnat, hRnat] at hco
    have hid := Nat.eq_of_mul_eq_mul_left hp0 hco
    unfold cobarD2
    have hL : fpSum hp0 (fun x => fpMul (omegaX p p hp0 hp0 x c) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) x a b)) =
        fpOfNat hp0 (natSum p (fun x1 => natSum p (fun x2 => natSum p (fun x3 =>
          natOmegaX p x1 x2 x3 (monI c).val (monJ hp0 c).val (monK hp0 c).val *
          natHeis x1 x2 x3 (monI a).val (monJ hp0 a).val (monK hp0 a).val (monI b).val (monJ hp0 b).val (monK hp0 b).val)))) := by
      rw [← fpSum_triple_ofNat hp0 hp0]
      apply fpSum_congr; intro x
      rw [omegaX_eq_natOmegaX, redDelta_heis_fin hp1 hp0 hpow, if_neg (fun h => h.elim ha hb), fpOfNat_mul]
    have hR : fpSum hp0 (fun y => fpMul (omegaX p p hp0 hp0 a y) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) y b c)) =
        fpOfNat hp0 (natSum p (fun y1 => natSum p (fun y2 => natSum p (fun y3 =>
          natOmegaX p (monI a).val (monJ hp0 a).val (monK hp0 a).val y1 y2 y3 *
          natHeis y1 y2 y3 (monI b).val (monJ hp0 b).val (monK hp0 b).val (monI c).val (monJ hp0 c).val (monK hp0 c).val)))) := by
      rw [← fpSum_triple_ofNat hp0 hp0]
      apply fpSum_congr; intro y
      rw [omegaX_eq_natOmegaX, redDelta_heis_fin hp1 hp0 hpow, if_neg (fun h => h.elim hb hc), fpOfNat_mul]
    exact (congrArg₂ fpSub hL hR).trans (by rw [hid, fpSub_self hp0])

private theorem omegaY_HStar_cocycle (p : Nat) (hp : IsOddPrime p) :
    IsCobar2Cocycle (Nat.lt_of_lt_of_le (by decide) hp.1) (HStar p hp)
      (omegaY p p (Nat.lt_of_lt_of_le (by decide) hp.1) (Nat.lt_of_lt_of_le (by decide) hp.1)) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hpow := isPPowerLike_prime hp
  unfold HStar
  refine ⟨omegaY_inAug2 hp hp0, fun (a b c : Fin (p * p * p)) => ?_⟩
  have haug : (∀ b : Fin (p * p * p), omegaY p p hp0 hp0 (monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩) b = fpZero hp0) ∧
              (∀ a : Fin (p * p * p), omegaY p p hp0 hp0 a (monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩) = fpZero hp0) :=
    (inAug2_std_iff (heisenbergCoalg_hasStdEps hp1 hp0) (fun a b => omegaY p p hp0 hp0 a b)).mp (omegaY_inAug2 hp hp0)
  by_cases habc : a = monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ ∨ b = monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ ∨ c = monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩
  · unfold cobarD2
    have hL : fpSum hp0 (fun x => fpMul (omegaY p p hp0 hp0 x c) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) x a b)) = fpZero hp0 := by
      apply fpSum_eq_zero; intro x
      rcases habc with ha | hb | hc
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inl ha), fpMul_zero]
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inr hb), fpMul_zero]
      · rw [hc, haug.2 x, fpZero_mul]
    have hR : fpSum hp0 (fun y => fpMul (omegaY p p hp0 hp0 a y) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) y b c)) = fpZero hp0 := by
      apply fpSum_eq_zero; intro y
      rcases habc with ha | hb | hc
      · rw [ha, haug.1 y, fpZero_mul]
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inl hb), fpMul_zero]
      · rw [redDelta_heis_fin hp1 hp0 hpow, if_pos (Or.inr hc), fpMul_zero]
    exact (congrArg₂ fpSub hL hR).trans (fpSub_self hp0 (fpZero hp0))
  · have ha : a ≠ monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ := fun h => habc (Or.inl h)
    have hb : b ≠ monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ := fun h => habc (Or.inr (Or.inl h))
    have hc : c ≠ monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ := fun h => habc (Or.inr (Or.inr h))
    have ha' := (monIdx_ne_unit_iff hp0 a).mp ha
    have hb' := (monIdx_ne_unit_iff hp0 b).mp hb
    have hc' := (monIdx_ne_unit_iff hp0 c).mp hc
    let B := 2 * p + 2
    have hco := natHeis_coassoc (B := B) 0 p 0
      (monI a).val (monJ hp0 a).val (monK hp0 a).val
      (monI b).val (monJ hp0 b).val (monK hp0 b).val
      (monI c).val (monJ hp0 c).val (monK hp0 c).val
      (by have := (monI a).isLt; have := (monI b).isLt; omega)
      (by have := (monJ hp0 a).isLt; have := (monJ hp0 b).isLt; omega)
      (by have := (monI b).isLt; have := (monI c).isLt; omega)
      (by have := (monJ hp0 b).isLt; have := (monJ hp0 c).isLt; omega)
      (by omega)
    unfold natHeisLHS natHeisRHS at hco
    have hLnat : natSum B (fun x1 => natSum B (fun x2 => natSum B (fun x3 =>
        natHeis 0 p 0 x1 x2 x3 (monI c).val (monJ hp0 c).val (monK hp0 c).val *
        natHeis x1 x2 x3 (monI a).val (monJ hp0 a).val (monK hp0 a).val (monI b).val (monJ hp0 b).val (monK hp0 b).val))) =
        p * natSum p (fun x1 => natSum p (fun x2 => natSum p (fun x3 =>
          natOmegaY p x1 x2 x3 (monI c).val (monJ hp0 c).val (monK hp0 c).val *
          natHeis x1 x2 x3 (monI a).val (monJ hp0 a).val (monK hp0 a).val (monI b).val (monJ hp0 b).val (monK hp0 b).val))) := by
      have hterm : ∀ x1 x2 x3,
          natHeis 0 p 0 x1 x2 x3 (monI c).val (monJ hp0 c).val (monK hp0 c).val *
          natHeis x1 x2 x3 (monI a).val (monJ hp0 a).val (monK hp0 a).val (monI b).val (monJ hp0 b).val (monK hp0 b).val =
          p * (natOmegaY p x1 x2 x3 (monI c).val (monJ hp0 c).val (monK hp0 c).val *
               natHeis x1 x2 x3 (monI a).val (monJ hp0 a).val (monK hp0 a).val (monI b).val (monJ hp0 b).val (monK hp0 b).val) := by
        intro x1 x2 x3
        by_cases hx0 : 0 < x1 ∨ 0 < x2 ∨ 0 < x3
        · rw [natHeis_y_p_eq hp x1 x2 x3 _ _ _ hx0 hc', Nat.mul_assoc]
        · have hx1 : x1 = 0 := by omega
          have hx2 : x2 = 0 := by omega
          have hx3 : x3 = 0 := by omega
          rw [hx1, hx2, hx3, natHeis_unit_target_zero _ _ _ _ _ _ ha', Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
      rw [natSum_congr (fun x1 _ => natSum_congr (fun x2 _ => natSum_congr (fun x3 _ => hterm x1 x2 x3)))]
      rw [natSum_extend (by omega : p ≤ B)]
      · rw [← natSum_mul_left]; apply natSum_congr; intro x1 _
        rw [natSum_extend (by omega : p ≤ B)]
        · rw [← natSum_mul_left]; apply natSum_congr; intro x2 _
          rw [natSum_extend (by omega : p ≤ B)]
          · rw [← natSum_mul_left]
          · intro x3 hx3 _; unfold natOmegaY; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]
        · intro x2 hx2 _
          rw [natSum_congr (g := fun _ => 0) (fun x3 _ => by unfold natOmegaY; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]
      · intro x1 hx1 _
        rw [natSum_congr (g := fun _ => 0) (fun x2 _ => by
          rw [natSum_congr (g := fun _ => 0) (fun x3 _ => by unfold natOmegaY; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]), natSum_zero]
    have hRnat : natSum B (fun y1 => natSum B (fun y2 => natSum B (fun y3 =>
        natHeis 0 p 0 (monI a).val (monJ hp0 a).val (monK hp0 a).val y1 y2 y3 *
        natHeis y1 y2 y3 (monI b).val (monJ hp0 b).val (monK hp0 b).val (monI c).val (monJ hp0 c).val (monK hp0 c).val))) =
        p * natSum p (fun y1 => natSum p (fun y2 => natSum p (fun y3 =>
          natOmegaY p (monI a).val (monJ hp0 a).val (monK hp0 a).val y1 y2 y3 *
          natHeis y1 y2 y3 (monI b).val (monJ hp0 b).val (monK hp0 b).val (monI c).val (monJ hp0 c).val (monK hp0 c).val))) := by
      have hterm : ∀ y1 y2 y3,
          natHeis 0 p 0 (monI a).val (monJ hp0 a).val (monK hp0 a).val y1 y2 y3 *
          natHeis y1 y2 y3 (monI b).val (monJ hp0 b).val (monK hp0 b).val (monI c).val (monJ hp0 c).val (monK hp0 c).val =
          p * (natOmegaY p (monI a).val (monJ hp0 a).val (monK hp0 a).val y1 y2 y3 *
               natHeis y1 y2 y3 (monI b).val (monJ hp0 b).val (monK hp0 b).val (monI c).val (monJ hp0 c).val (monK hp0 c).val) := by
        intro y1 y2 y3
        by_cases hy0 : 0 < y1 ∨ 0 < y2 ∨ 0 < y3
        · rw [natHeis_y_p_eq hp _ _ _ y1 y2 y3 ha' hy0, Nat.mul_assoc]
        · have hy1 : y1 = 0 := by omega
          have hy2 : y2 = 0 := by omega
          have hy3 : y3 = 0 := by omega
          rw [hy1, hy2, hy3, natHeis_unit_target_zero _ _ _ _ _ _ hb', Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
      rw [natSum_congr (fun y1 _ => natSum_congr (fun y2 _ => natSum_congr (fun y3 _ => hterm y1 y2 y3)))]
      rw [natSum_extend (by omega : p ≤ B)]
      · rw [← natSum_mul_left]; apply natSum_congr; intro y1 _
        rw [natSum_extend (by omega : p ≤ B)]
        · rw [← natSum_mul_left]; apply natSum_congr; intro y2 _
          rw [natSum_extend (by omega : p ≤ B)]
          · rw [← natSum_mul_left]
          · intro y3 hy3 _; unfold natOmegaY; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]
        · intro y2 hy2 _
          rw [natSum_congr (g := fun _ => 0) (fun y3 _ => by unfold natOmegaY; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]
      · intro y1 hy1 _
        rw [natSum_congr (g := fun _ => 0) (fun y2 _ => by
          rw [natSum_congr (g := fun _ => 0) (fun y3 _ => by unfold natOmegaY; rw [if_neg (by omega), Nat.zero_mul, Nat.mul_zero]), natSum_zero]), natSum_zero]
    rw [hLnat, hRnat] at hco
    have hid := Nat.eq_of_mul_eq_mul_left hp0 hco
    unfold cobarD2
    have hL : fpSum hp0 (fun x => fpMul (omegaY p p hp0 hp0 x c) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) x a b)) =
        fpOfNat hp0 (natSum p (fun x1 => natSum p (fun x2 => natSum p (fun x3 =>
          natOmegaY p x1 x2 x3 (monI c).val (monJ hp0 c).val (monK hp0 c).val *
          natHeis x1 x2 x3 (monI a).val (monJ hp0 a).val (monK hp0 a).val (monI b).val (monJ hp0 b).val (monK hp0 b).val)))) := by
      rw [← fpSum_triple_ofNat hp0 hp0]
      apply fpSum_congr; intro x
      rw [omegaY_eq_natOmegaY, redDelta_heis_fin hp1 hp0 hpow, if_neg (fun h => h.elim ha hb), fpOfNat_mul]
    have hR : fpSum hp0 (fun y => fpMul (omegaY p p hp0 hp0 a y) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) y b c)) =
        fpOfNat hp0 (natSum p (fun y1 => natSum p (fun y2 => natSum p (fun y3 =>
          natOmegaY p (monI a).val (monJ hp0 a).val (monK hp0 a).val y1 y2 y3 *
          natHeis y1 y2 y3 (monI b).val (monJ hp0 b).val (monK hp0 b).val (monI c).val (monJ hp0 c).val (monK hp0 c).val)))) := by
      rw [← fpSum_triple_ofNat hp0 hp0]
      apply fpSum_congr; intro y
      rw [omegaY_eq_natOmegaY, redDelta_heis_fin hp1 hp0 hpow, if_neg (fun h => h.elim hb hc), fpOfNat_mul]
    exact (congrArg₂ fpSub hL hR).trans (by rw [hid, fpSub_self hp0])

private theorem fpSum_five {p : Nat} (hp : 0 < p) (f : Fin 5 → Fin p) :
    fpSum hp f = fpAdd (f ⟨0, by decide⟩)
      (fpAdd (f ⟨1, by decide⟩) (fpAdd (f ⟨2, by decide⟩) (fpAdd (f ⟨3, by decide⟩) (f ⟨4, by decide⟩)))) := by
  simp only [fpSum, fpAdd_zero]; rfl

private theorem fpSum_two_nonzero {p n : Nat} (hp : 0 < p) (i1 i2 : Fin n) (hne : i1 ≠ i2)
    (f : Fin n → Fin p) (hzero : ∀ m, m ≠ i1 → m ≠ i2 → f m = fpZero hp) :
    fpSum hp f = fpAdd (f i1) (f i2) := by
  let g : Fin n → Fin p := fun m => if m = i1 then f i1 else fpZero hp
  let h : Fin n → Fin p := fun m => if m = i2 then f i2 else fpZero hp
  have hsplit : ∀ m, f m = fpAdd (g m) (h m) := by
    intro m
    by_cases h1 : m = i1
    · rw [h1]; simp only [g, h, if_pos rfl, if_neg hne, fpAdd_zero]
    · by_cases h2 : m = i2
      · rw [h2]; simp only [g, h, if_neg (Ne.symm hne), if_pos rfl, fpZero_add]
      · simp only [g, h, if_neg h1, if_neg h2, fpAdd_zero, hzero m h1 h2]
  rw [fpSum_congr hp hsplit, fpSum_add,
      fpSum_single hp i1 g (fun m hm => by simp [g, hm]),
      fpSum_single hp i2 h (fun m hm => by simp [h, hm])]
  simp only [g, h, if_pos rfl]

private def cXZ (p : Nat) (hp : IsOddPrime p) : Fin (p * p * p) → Fin (p * p * p) → Fin p :=
  let hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  let hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  let hp2 : 2 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  fun a b =>
    if a = monIdx ⟨1, hp1⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ ∧ b = monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨1, hp1⟩ then fpOne hp1
    else if a = monIdx ⟨2, hp2⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ ∧ b = monIdx ⟨0, hp0⟩ ⟨1, hp1⟩ ⟨0, hp0⟩ then fpOfNat hp0 ((p + 1) / 2)
    else fpZero hp0

private def cYZ (p : Nat) (hp : IsOddPrime p) : Fin (p * p * p) → Fin (p * p * p) → Fin p :=
  let hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  let hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  let hp2 : 2 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  fun a b =>
    if a = monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨1, hp1⟩ ∧ b = monIdx ⟨0, hp0⟩ ⟨1, hp1⟩ ⟨0, hp0⟩ then fpOne hp1
    else if a = monIdx ⟨1, hp1⟩ ⟨0, hp0⟩ ⟨0, hp0⟩ ∧ b = monIdx ⟨0, hp0⟩ ⟨2, hp2⟩ ⟨0, hp0⟩ then fpOfNat hp0 ((p + 1) / 2)
    else fpZero hp0

private theorem redDelta_heis_x_zero {p N : Nat} (hp : 1 < p) (hN : 1 < N) (hpow : IsPPowerLike p N)
    (a b : Fin (N * N * N)) :
    redDelta hp (heisenbergCoalg p N hp (Nat.lt_trans Nat.zero_lt_one hN))
      (monIdx ⟨1, hN⟩ ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩ ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩) a b =
    fpZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have hN0 : 0 < N := Nat.lt_trans Nat.zero_lt_one hN
  rw [redDelta_heis_fin hp hN0 hpow]
  split
  · rfl
  · next hne =>
    rw [monI_monIdx, monJ_monIdx, monK_monIdx]; unfold natHeis; dsimp only
    by_cases hlc : (monK hN0 a).val + (monK hN0 b).val ≤ 0
    · rw [if_pos hlc]
      by_cases hcond : 0 - (monK hN0 a).val - (monK hN0 b).val ≤ (monI a).val ∧
          0 - (monK hN0 a).val - (monK hN0 b).val ≤ (monJ hN0 b).val ∧
          (monI a).val - (0 - (monK hN0 a).val - (monK hN0 b).val) + (monI b).val = 1 ∧
          (monJ hN0 a).val + ((monJ hN0 b).val - (0 - (monK hN0 a).val - (monK hN0 b).val)) = 0
      · exfalso
        have ha' := (monIdx_ne_unit_iff hN0 a).mp (fun h => hne (Or.inl h))
        have hb' := (monIdx_ne_unit_iff hN0 b).mp (fun h => hne (Or.inr h))
        omega
      · rw [if_neg hcond, fpOfNat_zero]
    · rw [if_neg hlc, fpOfNat_zero]

private theorem redDelta_heis_y_zero {p N : Nat} (hp : 1 < p) (hN : 1 < N) (hpow : IsPPowerLike p N)
    (a b : Fin (N * N * N)) :
    redDelta hp (heisenbergCoalg p N hp (Nat.lt_trans Nat.zero_lt_one hN))
      (monIdx ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩ ⟨1, hN⟩ ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩) a b =
    fpZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have hN0 : 0 < N := Nat.lt_trans Nat.zero_lt_one hN
  rw [redDelta_heis_fin hp hN0 hpow]
  split
  · rfl
  · next hne =>
    rw [monI_monIdx, monJ_monIdx, monK_monIdx]; unfold natHeis; dsimp only
    by_cases hlc : (monK hN0 a).val + (monK hN0 b).val ≤ 0
    · rw [if_pos hlc]
      by_cases hcond : 0 - (monK hN0 a).val - (monK hN0 b).val ≤ (monI a).val ∧
          0 - (monK hN0 a).val - (monK hN0 b).val ≤ (monJ hN0 b).val ∧
          (monI a).val - (0 - (monK hN0 a).val - (monK hN0 b).val) + (monI b).val = 0 ∧
          (monJ hN0 a).val + ((monJ hN0 b).val - (0 - (monK hN0 a).val - (monK hN0 b).val)) = 1
      · exfalso
        have ha' := (monIdx_ne_unit_iff hN0 a).mp (fun h => hne (Or.inl h))
        have hb' := (monIdx_ne_unit_iff hN0 b).mp (fun h => hne (Or.inr h))
        omega
      · rw [if_neg hcond, fpOfNat_zero]
    · rw [if_neg hlc, fpOfNat_zero]

private theorem redDelta_heis_z_eq {p N : Nat} (hp : 1 < p) (hN : 1 < N) (hpow : IsPPowerLike p N)
    (a b : Fin (N * N * N)) :
    redDelta hp (heisenbergCoalg p N hp (Nat.lt_trans Nat.zero_lt_one hN))
      (monIdx ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩ ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩ ⟨1, hN⟩) a b =
    if a = monIdx ⟨1, hN⟩ ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩ ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩ ∧
       b = monIdx ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩ ⟨1, hN⟩ ⟨0, Nat.lt_trans Nat.zero_lt_one hN⟩
    then fpOne hp else fpZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have hN0 : 0 < N := Nat.lt_trans Nat.zero_lt_one hN
  rw [redDelta_heis_fin hp hN0 hpow]
  by_cases hxy : a = monIdx ⟨1, hN⟩ ⟨0, hN0⟩ ⟨0, hN0⟩ ∧ b = monIdx ⟨0, hN0⟩ ⟨1, hN⟩ ⟨0, hN0⟩
  · rw [if_pos hxy, hxy.1, hxy.2,
        if_neg (fun hor => hor.elim (monIdx_ne_unit_of_i Nat.zero_lt_one) (monIdx_ne_unit_of_j Nat.zero_lt_one)),
        monI_monIdx, monJ_monIdx, monK_monIdx, monI_monIdx, monJ_monIdx, monK_monIdx, monI_monIdx, monJ_monIdx, monK_monIdx]
    unfold natHeis; simp only [Nat.add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.le_refl, Nat.sub_self,
                               and_self, natBinom, Nat.mul_one, fpOfNat_one hp]
  · rw [if_neg hxy]
    split
    · rfl
    · next hne =>
      rw [monI_monIdx, monJ_monIdx, monK_monIdx]; unfold natHeis; dsimp only
      by_cases hlc : (monK hN0 a).val + (monK hN0 b).val ≤ 1
      · rw [if_pos hlc]
        by_cases hcond : 1 - (monK hN0 a).val - (monK hN0 b).val ≤ (monI a).val ∧
            1 - (monK hN0 a).val - (monK hN0 b).val ≤ (monJ hN0 b).val ∧
            (monI a).val - (1 - (monK hN0 a).val - (monK hN0 b).val) + (monI b).val = 0 ∧
            (monJ hN0 a).val + ((monJ hN0 b).val - (1 - (monK hN0 a).val - (monK hN0 b).val)) = 0
        · exfalso
          have ha' := (monIdx_ne_unit_iff hN0 a).mp (fun h => hne (Or.inl h))
          have hb' := (monIdx_ne_unit_iff hN0 b).mp (fun h => hne (Or.inr h))
          apply hxy
          exact ⟨by rw [← monIdx_eta hN0 a]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega,
                 by rw [← monIdx_eta hN0 b]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega⟩
        · rw [if_neg hcond, fpOfNat_zero]
      · rw [if_neg hlc, fpOfNat_zero]

private theorem redDelta_heis_x2_eq {p N : Nat} (hp : 1 < p) (hN : 2 < N) (hpow : IsPPowerLike p N)
    (a b : Fin (N * N * N)) :
    redDelta hp (heisenbergCoalg p N hp (Nat.lt_trans (by decide : 0 < 2) hN))
      (monIdx ⟨2, hN⟩ ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩ ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩) a b =
    if a = monIdx ⟨1, Nat.lt_trans (by decide : 1 < 2) hN⟩ ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩ ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩ ∧
       b = monIdx ⟨1, Nat.lt_trans (by decide : 1 < 2) hN⟩ ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩ ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩
    then fpOfNat (Nat.lt_trans Nat.zero_lt_one hp) 2 else fpZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have hN0 : 0 < N := Nat.lt_trans (by decide : 0 < 2) hN
  have hN1 : 1 < N := Nat.lt_trans (by decide : 1 < 2) hN
  rw [redDelta_heis_fin hp hN0 hpow]
  by_cases hxx : a = monIdx ⟨1, hN1⟩ ⟨0, hN0⟩ ⟨0, hN0⟩ ∧ b = monIdx ⟨1, hN1⟩ ⟨0, hN0⟩ ⟨0, hN0⟩
  · rw [if_pos hxx, hxx.1, hxx.2,
        if_neg (fun hor => hor.elim (monIdx_ne_unit_of_i Nat.zero_lt_one) (monIdx_ne_unit_of_i Nat.zero_lt_one)),
        monI_monIdx, monJ_monIdx, monK_monIdx, monI_monIdx, monJ_monIdx, monK_monIdx]
    unfold natHeis; simp only [Nat.add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.le_refl,
                               and_self, natBinom, Nat.mul_one]
  · rw [if_neg hxx]
    split
    · rfl
    · next hne =>
      rw [monI_monIdx, monJ_monIdx, monK_monIdx]; unfold natHeis; dsimp only
      by_cases hlc : (monK hN0 a).val + (monK hN0 b).val ≤ 0
      · rw [if_pos hlc]
        by_cases hcond : 0 - (monK hN0 a).val - (monK hN0 b).val ≤ (monI a).val ∧
            0 - (monK hN0 a).val - (monK hN0 b).val ≤ (monJ hN0 b).val ∧
            (monI a).val - (0 - (monK hN0 a).val - (monK hN0 b).val) + (monI b).val = 2 ∧
            (monJ hN0 a).val + ((monJ hN0 b).val - (0 - (monK hN0 a).val - (monK hN0 b).val)) = 0
        · exfalso
          have ha' := (monIdx_ne_unit_iff hN0 a).mp (fun h => hne (Or.inl h))
          have hb' := (monIdx_ne_unit_iff hN0 b).mp (fun h => hne (Or.inr h))
          apply hxx
          exact ⟨by rw [← monIdx_eta hN0 a]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega,
                 by rw [← monIdx_eta hN0 b]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega⟩
        · rw [if_neg hcond, fpOfNat_zero]
      · rw [if_neg hlc, fpOfNat_zero]

private theorem redDelta_heis_y2_eq {p N : Nat} (hp : 1 < p) (hN : 2 < N) (hpow : IsPPowerLike p N)
    (a b : Fin (N * N * N)) :
    redDelta hp (heisenbergCoalg p N hp (Nat.lt_trans (by decide : 0 < 2) hN))
      (monIdx ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩ ⟨2, hN⟩ ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩) a b =
    if a = monIdx ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩ ⟨1, Nat.lt_trans (by decide : 1 < 2) hN⟩ ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩ ∧
       b = monIdx ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩ ⟨1, Nat.lt_trans (by decide : 1 < 2) hN⟩ ⟨0, Nat.lt_trans (by decide : 0 < 2) hN⟩
    then fpOfNat (Nat.lt_trans Nat.zero_lt_one hp) 2 else fpZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have hN0 : 0 < N := Nat.lt_trans (by decide : 0 < 2) hN
  have hN1 : 1 < N := Nat.lt_trans (by decide : 1 < 2) hN
  rw [redDelta_heis_fin hp hN0 hpow]
  by_cases hyy : a = monIdx ⟨0, hN0⟩ ⟨1, hN1⟩ ⟨0, hN0⟩ ∧ b = monIdx ⟨0, hN0⟩ ⟨1, hN1⟩ ⟨0, hN0⟩
  · rw [if_pos hyy, hyy.1, hyy.2,
        if_neg (fun hor => hor.elim (monIdx_ne_unit_of_j Nat.zero_lt_one) (monIdx_ne_unit_of_j Nat.zero_lt_one)),
        monI_monIdx, monJ_monIdx, monK_monIdx, monI_monIdx, monJ_monIdx, monK_monIdx]
    unfold natHeis; simp only [Nat.add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.le_refl,
                               and_self, natBinom, Nat.one_mul, Nat.mul_one]
  · rw [if_neg hyy]
    split
    · rfl
    · next hne =>
      rw [monI_monIdx, monJ_monIdx, monK_monIdx]; unfold natHeis; dsimp only
      by_cases hlc : (monK hN0 a).val + (monK hN0 b).val ≤ 0
      · rw [if_pos hlc]
        by_cases hcond : 0 - (monK hN0 a).val - (monK hN0 b).val ≤ (monI a).val ∧
            0 - (monK hN0 a).val - (monK hN0 b).val ≤ (monJ hN0 b).val ∧
            (monI a).val - (0 - (monK hN0 a).val - (monK hN0 b).val) + (monI b).val = 0 ∧
            (monJ hN0 a).val + ((monJ hN0 b).val - (0 - (monK hN0 a).val - (monK hN0 b).val)) = 2
        · exfalso
          have ha' := (monIdx_ne_unit_iff hN0 a).mp (fun h => hne (Or.inl h))
          have hb' := (monIdx_ne_unit_iff hN0 b).mp (fun h => hne (Or.inr h))
          apply hyy
          exact ⟨by rw [← monIdx_eta hN0 a]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega,
                 by rw [← monIdx_eta hN0 b]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega⟩
        · rw [if_neg hcond, fpOfNat_zero]
      · rw [if_neg hlc, fpOfNat_zero]

private theorem fpMul_half_two {p : Nat} (hp : IsOddPrime p) :
    fpMul (fpOfNat (Nat.lt_of_lt_of_le (by decide) hp.1) ((p + 1) / 2))
          (fpOfNat (Nat.lt_of_lt_of_le (by decide) hp.1) 2) =
    fpOne (Nat.lt_of_lt_of_le (by decide) hp.1) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  rw [← fpOfNat_mul]
  have hmul : (p + 1) / 2 * 2 = p + 1 := by have := hp.2.1; omega
  rw [hmul]
  apply Fin.ext; simp only [fpOfNat, fpOne]
  rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp1]

private theorem cXZ_HStar_cocycle (p : Nat) (hp : IsOddPrime p) :
    IsCobar2Cocycle (Nat.lt_of_lt_of_le (by decide) hp.1) (HStar p hp) (cXZ p hp) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp2 : 2 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hpow := isPPowerLike_prime hp
  unfold HStar
  let ex : Fin (p * p * p) := monIdx ⟨1, hp1⟩ ⟨0, hp0⟩ ⟨0, hp0⟩
  let ey : Fin (p * p * p) := monIdx ⟨0, hp0⟩ ⟨1, hp1⟩ ⟨0, hp0⟩
  let ez : Fin (p * p * p) := monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨1, hp1⟩
  let ex2 : Fin (p * p * p) := monIdx ⟨2, hp2⟩ ⟨0, hp0⟩ ⟨0, hp0⟩
  have hne_x_x2 : ex ≠ ex2 := fun h => by have := congrArg Fin.val (monIdx_inj h).1; dsimp only at this; omega
  have hne_z_y : ez ≠ ey := fun h => by have := congrArg Fin.val (monIdx_inj h).2.2; dsimp only at this; omega
  refine ⟨?_, fun (a b c : Fin (p * p * p)) => ?_⟩
  · refine (inAug2_std_iff (heisenbergCoalg_hasStdEps hp1 hp0) (fun a b => cXZ p hp a b)).mpr ⟨?_, ?_⟩
    · intro b; unfold cXZ heisenbergCoalg; dsimp only
      rw [if_neg (fun h => (monIdx_ne_unit_of_i Nat.zero_lt_one) h.1.symm),
          if_neg (fun h => (monIdx_ne_unit_of_i (by decide : 0 < 2)) h.1.symm)]
    · intro a; unfold cXZ heisenbergCoalg; dsimp only
      rw [if_neg (fun h => (monIdx_ne_unit_of_k Nat.zero_lt_one) h.2.symm),
          if_neg (fun h => (monIdx_ne_unit_of_j Nat.zero_lt_one) h.2.symm)]
  · unfold cobarD2
    have hL : fpSum hp0 (fun x => fpMul (cXZ p hp x c) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) x a b)) =
        if a = ex ∧ b = ex ∧ c = ey then fpOne hp1 else fpZero hp0 := by
      rw [fpSum_two_nonzero hp0 ex ex2 hne_x_x2]
      · rw [redDelta_heis_x_zero hp1 hp1 hpow, fpMul_zero, fpZero_add, redDelta_heis_x2_eq hp1 hp2 hpow]
        unfold cXZ
        rw [if_neg (fun h => hne_x_x2.symm h.1)]
        by_cases h : a = ex ∧ b = ex ∧ c = ey
        · rw [if_pos h, if_pos ⟨rfl, h.2.2⟩, if_pos ⟨h.1, h.2.1⟩, fpMul_half_two hp]
        · rw [if_neg h]
          by_cases hc : c = ey
          · rw [if_pos ⟨rfl, hc⟩, if_neg (fun hab => h ⟨hab.1, hab.2, hc⟩), fpMul_zero]
          · rw [if_neg (fun hc' => hc hc'.2), fpZero_mul]
      · intro m hm1 hm2
        unfold cXZ
        rw [if_neg (fun h => hm1 h.1), if_neg (fun h => hm2 h.1), fpZero_mul]
    have hR : fpSum hp0 (fun y => fpMul (cXZ p hp a y) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) y b c)) =
        if a = ex ∧ b = ex ∧ c = ey then fpOne hp1 else fpZero hp0 := by
      rw [fpSum_two_nonzero hp0 ez ey hne_z_y]
      · rw [redDelta_heis_y_zero hp1 hp1 hpow, fpMul_zero, fpAdd_zero, redDelta_heis_z_eq hp1 hp1 hpow]
        unfold cXZ
        by_cases h : a = ex ∧ b = ex ∧ c = ey
        · rw [if_pos h, if_pos ⟨h.1, rfl⟩, if_pos ⟨h.2.1, h.2.2⟩, fpOne_mul]
        · rw [if_neg h]
          by_cases ha : a = ex
          · rw [if_pos ⟨ha, rfl⟩, if_neg (fun hbc => h ⟨ha, hbc.1, hbc.2⟩), fpMul_zero]
          · rw [if_neg (fun h' => ha h'.1), if_neg (fun h' => hne_z_y h'.2), fpZero_mul]
      · intro m hm1 hm2
        unfold cXZ
        rw [if_neg (fun h => hm1 h.2), if_neg (fun h => hm2 h.2), fpZero_mul]
    exact (congrArg₂ fpSub hL hR).trans (fpSub_self hp0 _)

private theorem cYZ_HStar_cocycle (p : Nat) (hp : IsOddPrime p) :
    IsCobar2Cocycle (Nat.lt_of_lt_of_le (by decide) hp.1) (HStar p hp) (cYZ p hp) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp2 : 2 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hpow := isPPowerLike_prime hp
  unfold HStar
  let ex : Fin (p * p * p) := monIdx ⟨1, hp1⟩ ⟨0, hp0⟩ ⟨0, hp0⟩
  let ey : Fin (p * p * p) := monIdx ⟨0, hp0⟩ ⟨1, hp1⟩ ⟨0, hp0⟩
  let ez : Fin (p * p * p) := monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨1, hp1⟩
  let ey2 : Fin (p * p * p) := monIdx ⟨0, hp0⟩ ⟨2, hp2⟩ ⟨0, hp0⟩
  have hne_z_x : ez ≠ ex := fun h => by have := congrArg Fin.val (monIdx_inj h).2.2; dsimp only at this; omega
  have hne_y_y2 : ey ≠ ey2 := fun h => by have := congrArg Fin.val (monIdx_inj h).2.1; dsimp only at this; omega
  refine ⟨?_, fun (a b c : Fin (p * p * p)) => ?_⟩
  · refine (inAug2_std_iff (heisenbergCoalg_hasStdEps hp1 hp0) (fun a b => cYZ p hp a b)).mpr ⟨?_, ?_⟩
    · intro b; unfold cYZ heisenbergCoalg; dsimp only
      rw [if_neg (fun h => (monIdx_ne_unit_of_k Nat.zero_lt_one) h.1.symm),
          if_neg (fun h => (monIdx_ne_unit_of_i Nat.zero_lt_one) h.1.symm)]
    · intro a; unfold cYZ heisenbergCoalg; dsimp only
      rw [if_neg (fun h => (monIdx_ne_unit_of_j Nat.zero_lt_one) h.2.symm),
          if_neg (fun h => (monIdx_ne_unit_of_j (by decide : 0 < 2)) h.2.symm)]
  · unfold cobarD2
    have hL : fpSum hp0 (fun x => fpMul (cYZ p hp x c) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) x a b)) =
        if a = ex ∧ b = ey ∧ c = ey then fpOne hp1 else fpZero hp0 := by
      rw [fpSum_two_nonzero hp0 ez ex hne_z_x]
      · rw [redDelta_heis_x_zero hp1 hp1 hpow, fpMul_zero, fpAdd_zero, redDelta_heis_z_eq hp1 hp1 hpow]
        unfold cYZ
        by_cases h : a = ex ∧ b = ey ∧ c = ey
        · rw [if_pos h, if_pos ⟨rfl, h.2.2⟩, if_pos ⟨h.1, h.2.1⟩, fpOne_mul]
        · rw [if_neg h]
          by_cases hc : c = ey
          · rw [if_pos ⟨rfl, hc⟩, if_neg (fun hab => h ⟨hab.1, hab.2, hc⟩), fpMul_zero]
          · rw [if_neg (fun h' => hc h'.2), if_neg (fun h' => hne_z_x h'.1), fpZero_mul]
      · intro m hm1 hm2
        unfold cYZ
        rw [if_neg (fun h => hm1 h.1), if_neg (fun h => hm2 h.1), fpZero_mul]
    have hR : fpSum hp0 (fun y => fpMul (cYZ p hp a y) (redDelta hp1 (heisenbergCoalg p p hp1 hp0) y b c)) =
        if a = ex ∧ b = ey ∧ c = ey then fpOne hp1 else fpZero hp0 := by
      rw [fpSum_two_nonzero hp0 ey ey2 hne_y_y2]
      · rw [redDelta_heis_y_zero hp1 hp1 hpow, fpMul_zero, fpZero_add, redDelta_heis_y2_eq hp1 hp2 hpow]
        unfold cYZ
        rw [if_neg (fun h => hne_y_y2.symm h.2)]
        by_cases h : a = ex ∧ b = ey ∧ c = ey
        · rw [if_pos h, if_pos ⟨h.1, rfl⟩, if_pos ⟨h.2.1, h.2.2⟩, fpMul_half_two hp]
        · rw [if_neg h]
          by_cases ha : a = ex
          · rw [if_pos ⟨ha, rfl⟩, if_neg (fun hbc => h ⟨ha, hbc.1, hbc.2⟩), fpMul_zero]
          · rw [if_neg (fun h' => ha h'.1), fpZero_mul]
      · intro m hm1 hm2
        unfold cYZ
        rw [if_neg (fun h => hm1 h.2), if_neg (fun h => hm2 h.2), fpZero_mul]
    exact (congrArg₂ fpSub hL hR).trans (fpSub_self hp0 _)

private theorem cobarD1_HStar_vanish_sum_p {p : Nat} (hp : IsOddPrime p)
    (v : Fin (HStar p hp).dim → Fin p)
    (a b : Fin (p * p * p))
    (hge : p ≤ (monI a).val + (monI b).val ∨ p ≤ (monJ (Nat.lt_of_lt_of_le (by decide) hp.1) a).val + (monJ (Nat.lt_of_lt_of_le (by decide) hp.1) b).val ∨
           p ≤ (monK (Nat.lt_of_lt_of_le (by decide) hp.1) a).val + (monK (Nat.lt_of_lt_of_le (by decide) hp.1) b).val)
    (hk3 : (monI a).val = 0 ∨ (monJ (Nat.lt_of_lt_of_le (by decide) hp.1) b).val = 0) :
    cobarD1 (Nat.lt_of_lt_of_le (by decide) hp.1) (HStar p hp) v a b =
    fpZero (Nat.lt_of_lt_of_le (by decide) hp.1) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hpow := isPPowerLike_prime hp
  unfold cobarD1 HStar
  apply fpSum_eq_zero; intro (m : Fin (p * p * p))
  rw [redDelta_heis_fin hp1 hp0 hpow]
  split
  · rw [fpMul_zero]
  · unfold natHeis
    by_cases hlc : (monK hp0 a).val + (monK hp0 b).val ≤ (monK hp0 m).val
    · rw [if_pos hlc]; dsimp only
      have hneg : ¬ ((monK hp0 m).val - (monK hp0 a).val - (monK hp0 b).val ≤ (monI a).val ∧
          (monK hp0 m).val - (monK hp0 a).val - (monK hp0 b).val ≤ (monJ hp0 b).val ∧
          (monI a).val - ((monK hp0 m).val - (monK hp0 a).val - (monK hp0 b).val) + (monI b).val = (monI m).val ∧
          (monJ hp0 a).val + ((monJ hp0 b).val - ((monK hp0 m).val - (monK hp0 a).val - (monK hp0 b).val)) = (monJ hp0 m).val) := by
        intro hcond
        have hm1 := (monI m).isLt; have hm2 := (monJ hp0 m).isLt; have hm3 := (monK hp0 m).isLt
        omega
      rw [if_neg hneg, fpOfNat_zero, fpMul_zero]
    · rw [if_neg hlc, fpOfNat_zero, fpMul_zero]

private theorem ext2DimAtLeast_HStar_and_omegaZ (p : Nat) (hp : IsOddPrime p) :
    let hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    let hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    Ext2DimAtLeast hp1 (HStar p hp) 5 ∧
    ¬ IsCobar2Coboundary hp1 (HStar p hp) (omegaZ p p hp0 hp0) := by
  intro hp0 hp1
  have hp2 : 2 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hpow := isPPowerLike_prime hp
  let coc : Fin 5 → (Fin (HStar p hp).dim → Fin (HStar p hp).dim → Fin p) := fun idx a b =>
    if idx.val = 0 then omegaX p p hp0 hp0 a b
    else if idx.val = 1 then omegaY p p hp0 hp0 a b
    else if idx.val = 2 then cXZ p hp a b
    else if idx.val = 3 then cYZ p hp a b
    else omegaZ p p hp0 hp0 a b
  have hcoc_ind : ∀ c : Fin 5 → Fin p,
      IsCobar2Coboundary hp1 (HStar p hp) (fun a b => fpSum hp0 (fun i => fpMul (c i) (coc i a b))) →
      ∀ i, c i = fpZero hp0 := by
    intro c ⟨v, _, hv⟩
    let ex : Fin (p * p * p) := monIdx ⟨1, hp1⟩ ⟨0, hp0⟩ ⟨0, hp0⟩
    let exm : Fin (p * p * p) := monIdx ⟨p - 1, by omega⟩ ⟨0, hp0⟩ ⟨0, hp0⟩
    let ey : Fin (p * p * p) := monIdx ⟨0, hp0⟩ ⟨1, hp1⟩ ⟨0, hp0⟩
    let eym : Fin (p * p * p) := monIdx ⟨0, hp0⟩ ⟨p - 1, by omega⟩ ⟨0, hp0⟩
    let ez : Fin (p * p * p) := monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨1, hp1⟩
    let ezm : Fin (p * p * p) := monIdx ⟨0, hp0⟩ ⟨0, hp0⟩ ⟨p - 1, by omega⟩
    have hc0 : c ⟨0, by decide⟩ = fpZero hp0 := by
      have h := hv ex exm
      have hd := cobarD1_HStar_vanish_sum_p hp v ex exm
        (Or.inl (by simp only [ex, exm, monI_monIdx]; omega))
        (Or.inr (by simp only [exm, monJ_monIdx]))
      rw [hd] at h
      dsimp only at h; rw [fpSum_five] at h
      simp only [coc, Nat.reduceEqDiff, ↓reduceIte] at h
      have h0 : omegaX p p hp0 hp0 ex exm = fpOne hp1 := by
        rw [omegaX_eq_natOmegaX]; unfold natOmegaX
        simp only [ex, exm, monI_monIdx, monJ_monIdx, monK_monIdx]
        rw [if_pos ⟨trivial, trivial, trivial, trivial, Nat.zero_lt_one, hp1, by omega⟩, natBinom_one, Nat.div_self hp0, fpOfNat_one hp1]
      have h1 : omegaY p p hp0 hp0 ex exm = fpZero hp0 := by
        rw [omegaY_eq_natOmegaY]; unfold natOmegaY
        simp only [ex, exm, monI_monIdx, monJ_monIdx, monK_monIdx]; rw [if_neg (by omega), fpOfNat_zero]
      have h2 : cXZ p hp ex exm = fpZero hp0 := by
        unfold cXZ
        rw [if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.2).2.2; dsimp only at this; omega),
            if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega)]
      have h3 : cYZ p hp ex exm = fpZero hp0 := by
        unfold cYZ
        rw [if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega),
            if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.2).2.1; dsimp only at this; omega)]
      have h4 : omegaZ p p hp0 hp0 ex exm = fpZero hp0 := by
        rw [omegaZ_eq_natOmegaZ]; unfold natOmegaZ
        simp only [ex, exm, monI_monIdx, monJ_monIdx, monK_monIdx]; rw [if_neg (by omega), fpOfNat_zero]
      simp only [h0, h1, h2, h3, h4, fpMul_one, fpMul_zero, fpAdd_zero] at h
      exact h.symm
    have hc1 : c ⟨1, by decide⟩ = fpZero hp0 := by
      have h := hv ey eym
      have hd := cobarD1_HStar_vanish_sum_p hp v ey eym
        (Or.inr (Or.inl (by simp only [ey, eym, monJ_monIdx]; omega)))
        (Or.inl (by simp only [ey, monI_monIdx]))
      rw [hd] at h
      dsimp only at h; rw [fpSum_five] at h
      simp only [coc, Nat.reduceEqDiff, ↓reduceIte] at h
      have h0 : omegaX p p hp0 hp0 ey eym = fpZero hp0 := by
        rw [omegaX_eq_natOmegaX]; unfold natOmegaX
        simp only [ey, eym, monI_monIdx, monJ_monIdx, monK_monIdx]; rw [if_neg (by omega), fpOfNat_zero]
      have h1 : omegaY p p hp0 hp0 ey eym = fpOne hp1 := by
        rw [omegaY_eq_natOmegaY]; unfold natOmegaY
        simp only [ey, eym, monI_monIdx, monJ_monIdx, monK_monIdx]
        rw [if_pos ⟨trivial, trivial, trivial, trivial, Nat.zero_lt_one, hp1, by omega⟩, natBinom_one, Nat.div_self hp0, fpOfNat_one hp1]
      have h2 : cXZ p hp ey eym = fpZero hp0 := by
        unfold cXZ
        rw [if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega),
            if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega)]
      have h3 : cYZ p hp ey eym = fpZero hp0 := by
        unfold cYZ
        rw [if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).2.2; dsimp only at this; omega),
            if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega)]
      have h4 : omegaZ p p hp0 hp0 ey eym = fpZero hp0 := by
        rw [omegaZ_eq_natOmegaZ]; unfold natOmegaZ
        simp only [ey, eym, monI_monIdx, monJ_monIdx, monK_monIdx]; rw [if_neg (by omega), fpOfNat_zero]
      simp only [h0, h1, h2, h3, h4, fpMul_one, fpMul_zero, fpAdd_zero, fpZero_add] at h
      exact h.symm
    have hc4 : c ⟨4, by decide⟩ = fpZero hp0 := by
      have h := hv ez ezm
      have hd := cobarD1_HStar_vanish_sum_p hp v ez ezm
        (Or.inr (Or.inr (by simp only [ez, ezm, monK_monIdx]; omega)))
        (Or.inl (by simp only [ez, monI_monIdx]))
      rw [hd] at h
      dsimp only at h; rw [fpSum_five] at h
      simp only [coc, Nat.reduceEqDiff, ↓reduceIte] at h
      have h0 : omegaX p p hp0 hp0 ez ezm = fpZero hp0 := by
        rw [omegaX_eq_natOmegaX]; unfold natOmegaX
        simp only [ez, ezm, monI_monIdx, monJ_monIdx, monK_monIdx]; rw [if_neg (by omega), fpOfNat_zero]
      have h1 : omegaY p p hp0 hp0 ez ezm = fpZero hp0 := by
        rw [omegaY_eq_natOmegaY]; unfold natOmegaY
        simp only [ez, ezm, monI_monIdx, monJ_monIdx, monK_monIdx]; rw [if_neg (by omega), fpOfNat_zero]
      have h2 : cXZ p hp ez ezm = fpZero hp0 := by
        unfold cXZ
        rw [if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega),
            if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega)]
      have h3 : cYZ p hp ez ezm = fpZero hp0 := by
        unfold cYZ
        rw [if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.2).2.1; dsimp only at this; omega),
            if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega)]
      have h4 : omegaZ p p hp0 hp0 ez ezm = fpOne hp1 := by
        rw [omegaZ_eq_natOmegaZ]; unfold natOmegaZ
        simp only [ez, ezm, monI_monIdx, monJ_monIdx, monK_monIdx]
        rw [if_pos ⟨trivial, trivial, trivial, by omega, hp1, by omega, hp0⟩, natBinom_one, natBinom_self, Nat.mul_one,
            Nat.div_self hp0, fpOfNat_one hp1]
      simp only [h0, h1, h2, h3, h4, fpMul_one, fpMul_zero, fpZero_add] at h
      exact h.symm
    have hc2 : c ⟨2, by decide⟩ = fpZero hp0 := by
      have h1 := hv ex ez
      have h2 := hv ez ex
      have hd1 : cobarD1 hp1 (HStar p hp) v ex ez = v (monIdx ⟨1, hp1⟩ ⟨0, hp0⟩ ⟨1, hp1⟩) := by
        unfold HStar
        have hc := cobarD1_heis_k3_zero hp1 hp0 hpow v ex ez
          (monIdx_ne_unit_of_i Nat.zero_lt_one) (monIdx_ne_unit_of_k Nat.zero_lt_one)
          (Or.inr (by simp [ez, monJ_monIdx]))
          (by simp [ex, ez, monI_monIdx, hp1]) (by simp [ex, ez, monJ_monIdx, hp0]) (by simp [ex, ez, monK_monIdx, hp1])
        rw [hc]
        have hcoeff : fpOfNat hp0 (natBinom ((monI ex).val + (monI ez).val) (monI ex).val *
            natBinom ((monJ hp0 ex).val + (monJ hp0 ez).val) (monJ hp0 ex).val *
            natBinom ((monK hp0 ex).val + (monK hp0 ez).val) (monK hp0 ex).val) = fpOne hp1 := by
          simp [ex, ez, monI_monIdx, monJ_monIdx, monK_monIdx, natBinom, natBinom_self, fpOfNat_one hp1]
        rw [hcoeff, fpMul_one]
        congr 1; congr 1 <;> apply Fin.ext <;> simp [ex, ez, monI_monIdx, monJ_monIdx, monK_monIdx]
      have hd2 : cobarD1 hp1 (HStar p hp) v ez ex = v (monIdx ⟨1, hp1⟩ ⟨0, hp0⟩ ⟨1, hp1⟩) := by
        unfold HStar
        have hc := cobarD1_heis_k3_zero hp1 hp0 hpow v ez ex
          (monIdx_ne_unit_of_k Nat.zero_lt_one) (monIdx_ne_unit_of_i Nat.zero_lt_one)
          (Or.inl (by simp [ez, monI_monIdx]))
          (by simp [ex, ez, monI_monIdx, hp1]) (by simp [ex, ez, monJ_monIdx, hp0]) (by simp [ex, ez, monK_monIdx, hp1])
        rw [hc]
        have hcoeff : fpOfNat hp0 (natBinom ((monI ez).val + (monI ex).val) (monI ez).val *
            natBinom ((monJ hp0 ez).val + (monJ hp0 ex).val) (monJ hp0 ez).val *
            natBinom ((monK hp0 ez).val + (monK hp0 ex).val) (monK hp0 ez).val) = fpOne hp1 := by
          simp [ex, ez, monI_monIdx, monJ_monIdx, monK_monIdx, natBinom, natBinom_self, fpOfNat_one hp1]
        rw [hcoeff, fpMul_one]
        congr 1; congr 1 <;> apply Fin.ext <;> simp [ex, ez, monI_monIdx, monJ_monIdx, monK_monIdx]
      have heq := (hd1.symm.trans h1).symm.trans (hd2.symm.trans h2)
      dsimp only at heq; rw [fpSum_five, fpSum_five] at heq
      simp only [coc, Nat.reduceEqDiff, ↓reduceIte, hc0, hc1, hc4, fpZero_mul, fpZero_add, fpAdd_zero] at heq
      have ha1 : cXZ p hp ex ez = fpOne hp1 := by unfold cXZ; rw [if_pos ⟨rfl, rfl⟩]
      have ha2 : cYZ p hp ex ez = fpZero hp0 := by
        unfold cYZ
        rw [if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega),
            if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.2).2.2; dsimp only at this; omega)]
      have hb1 : cXZ p hp ez ex = fpZero hp0 := by
        unfold cXZ
        rw [if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega),
            if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega)]
      have hb2 : cYZ p hp ez ex = fpZero hp0 := by
        unfold cYZ
        rw [if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.2).1; dsimp only at this; omega),
            if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega)]
      simp only [ha1, ha2, hb1, hb2, fpMul_one, fpMul_zero, fpAdd_zero] at heq
      exact heq
    have hc3 : c ⟨3, by decide⟩ = fpZero hp0 := by
      have h1 := hv ez ey
      have h2 := hv ey ez
      have hd1 : cobarD1 hp1 (HStar p hp) v ez ey = v (monIdx ⟨0, hp0⟩ ⟨1, hp1⟩ ⟨1, hp1⟩) := by
        unfold HStar
        have hc := cobarD1_heis_k3_zero hp1 hp0 hpow v ez ey
          (monIdx_ne_unit_of_k Nat.zero_lt_one) (monIdx_ne_unit_of_j Nat.zero_lt_one)
          (Or.inl (by simp [ez, monI_monIdx]))
          (by simp [ey, ez, monI_monIdx, hp0]) (by simp [ey, ez, monJ_monIdx, hp1]) (by simp [ey, ez, monK_monIdx, hp1])
        rw [hc]
        have hcoeff : fpOfNat hp0 (natBinom ((monI ez).val + (monI ey).val) (monI ez).val *
            natBinom ((monJ hp0 ez).val + (monJ hp0 ey).val) (monJ hp0 ez).val *
            natBinom ((monK hp0 ez).val + (monK hp0 ey).val) (monK hp0 ez).val) = fpOne hp1 := by
          simp [ey, ez, monI_monIdx, monJ_monIdx, monK_monIdx, natBinom, natBinom_self, fpOfNat_one hp1]
        rw [hcoeff, fpMul_one]
        congr 1; congr 1 <;> apply Fin.ext <;> simp [ey, ez, monI_monIdx, monJ_monIdx, monK_monIdx]
      have hd2 : cobarD1 hp1 (HStar p hp) v ey ez = v (monIdx ⟨0, hp0⟩ ⟨1, hp1⟩ ⟨1, hp1⟩) := by
        unfold HStar
        have hc := cobarD1_heis_k3_zero hp1 hp0 hpow v ey ez
          (monIdx_ne_unit_of_j Nat.zero_lt_one) (monIdx_ne_unit_of_k Nat.zero_lt_one)
          (Or.inl (by simp [ey, monI_monIdx]))
          (by simp [ey, ez, monI_monIdx, hp0]) (by simp [ey, ez, monJ_monIdx, hp1]) (by simp [ey, ez, monK_monIdx, hp1])
        rw [hc]
        have hcoeff : fpOfNat hp0 (natBinom ((monI ey).val + (monI ez).val) (monI ey).val *
            natBinom ((monJ hp0 ey).val + (monJ hp0 ez).val) (monJ hp0 ey).val *
            natBinom ((monK hp0 ey).val + (monK hp0 ez).val) (monK hp0 ey).val) = fpOne hp1 := by
          simp [ey, ez, monI_monIdx, monJ_monIdx, monK_monIdx, natBinom, natBinom_self, fpOfNat_one hp1]
        rw [hcoeff, fpMul_one]
        congr 1; congr 1 <;> apply Fin.ext <;> simp [ey, ez, monI_monIdx, monJ_monIdx, monK_monIdx]
      have heq := (hd1.symm.trans h1).symm.trans (hd2.symm.trans h2)
      dsimp only at heq; rw [fpSum_five, fpSum_five] at heq
      simp only [coc, Nat.reduceEqDiff, ↓reduceIte, hc0, hc1, hc2, hc4, fpZero_mul, fpZero_add, fpAdd_zero] at heq
      have ha1 : cYZ p hp ez ey = fpOne hp1 := by unfold cYZ; rw [if_pos ⟨rfl, rfl⟩]
      have hb1 : cYZ p hp ey ez = fpZero hp0 := by
        unfold cYZ
        rw [if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).2.2; dsimp only at this; omega),
            if_neg (fun h' => by have := congrArg Fin.val (monIdx_inj h'.1).1; dsimp only at this; omega)]
      rw [ha1, hb1, fpMul_one, fpMul_zero] at heq
      exact heq
    intro idx
    match idx with
    | ⟨0, _⟩ => exact hc0
    | ⟨1, _⟩ => exact hc1
    | ⟨2, _⟩ => exact hc2
    | ⟨3, _⟩ => exact hc3
    | ⟨4, _⟩ => exact hc4
  refine ⟨⟨coc, ?_, hcoc_ind⟩, ?_⟩
  · intro idx
    match idx with
    | ⟨0, _⟩ => exact omegaX_HStar_cocycle p hp
    | ⟨1, _⟩ => exact omegaY_HStar_cocycle p hp
    | ⟨2, _⟩ => exact cXZ_HStar_cocycle p hp
    | ⟨3, _⟩ => exact cYZ_HStar_cocycle p hp
    | ⟨4, _⟩ => exact omegaZ_HStar_cocycle p hp
  · intro hcob
    let c : Fin 5 → Fin p := fun i => if i.val = 4 then fpOne hp1 else fpZero hp0
    have hsum : (fun a b => fpSum hp0 (fun i => fpMul (c i) (coc i a b))) = omegaZ p p hp0 hp0 := by
      funext a b
      rw [fpSum_five]
      simp only [c, coc, Nat.reduceEqDiff, ↓reduceIte, fpZero_mul, fpOne_mul, fpZero_add]
    have h4 := hcoc_ind c (by rw [hsum]; exact hcob) ⟨4, by decide⟩
    simp only [c, ↓reduceIte] at h4
    have hval := congrArg Fin.val h4
    simp only [fpOne, fpZero] at hval
    omega

private theorem ext2DimAtLeast_tensor {p d1 d2 e1 e2 : Nat} (hp : IsOddPrime p)
    {hp1 : 1 < p} {C D : RawCoalg p} {hD : 0 < D.dim}
    (hC : IsCoalg hp1 C)
    (hDc : IsCoalg hp1 D)
    (hCeps : HasStdEps hp1 C)
    (hDeps : HasStdEps hp1 D)
    (hE1C : Ext1Dim hp1 C d1)
    (hE1D : Ext1Dim hp1 D d2)
    (hE2C : Ext2DimAtLeast hp1 C e1)
    (hE2D : Ext2DimAtLeast hp1 D e2)
    (hd2 : 0 < d2) :
    Ext2DimAtLeast hp1 (coalgTensor C D hD) (e1 + e2 + d1 * d2) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  have hCD : IsCoalg hp1 (coalgTensor C D hD) := coalgTensor_isCoalg hC hDc
  have hCDeps : HasStdEps hp1 (coalgTensor C D hD) := coalgTensor_hasStdEps hCeps hDeps
  obtain ⟨bC, hbC_prim, hbC_ind, _⟩ := hE1C
  obtain ⟨bD, hbD_prim, hbD_ind, _⟩ := hE1D
  obtain ⟨cocC, hcocC_coc, hcocC_ind⟩ := hE2C
  obtain ⟨cocD, hcocD_coc, hcocD_ind⟩ := hE2D
  let W1 : Fin e1 → Fin (C.dim * D.dim) → Fin (C.dim * D.dim) → Fin p := fun i a b =>
    if pairSnd hD a = D.unitIdx ∧ pairSnd hD b = D.unitIdx then cocC i (pairFst a) (pairFst b) else fpZero hp0
  let W2 : Fin e2 → Fin (C.dim * D.dim) → Fin (C.dim * D.dim) → Fin p := fun j a b =>
    if pairFst a = C.unitIdx ∧ pairFst b = C.unitIdx then cocD j (pairSnd hD a) (pairSnd hD b) else fpZero hp0
  let W3 : Fin (d1 * d2) → Fin (C.dim * D.dim) → Fin (C.dim * D.dim) → Fin p := fun k a b =>
    let r := pairFst k
    let s := pairSnd hd2 k
    fpSub
      (if pairSnd hD a = D.unitIdx ∧ pairFst b = C.unitIdx then fpMul (bC r (pairFst a)) (bD s (pairSnd hD b)) else fpZero hp0)
      (if pairFst a = C.unitIdx ∧ pairSnd hD b = D.unitIdx then fpMul (bD s (pairSnd hD a)) (bC r (pairFst b)) else fpZero hp0)
  let coc : Fin (e1 + e2 + d1 * d2) → Fin (C.dim * D.dim) → Fin (C.dim * D.dim) → Fin p := fun idx =>
    if h1 : idx.val < e1 then W1 ⟨idx.val, h1⟩
    else if h2 : idx.val < e1 + e2 then W2 ⟨idx.val - e1, by omega⟩
    else W3 ⟨idx.val - (e1 + e2), by omega⟩
  have hW1_coc : ∀ i, IsCobar2Cocycle hp1 (coalgTensor C D hD) (W1 i) := by
    intro i
    have haugC := (inAug2_std_iff hCeps (cocC i)).mp (hcocC_coc i).1
    refine ⟨(inAug2_std_iff hCDeps (W1 i)).mpr ⟨?_, ?_⟩, fun (a b c : Fin (C.dim * D.dim)) => ?_⟩
    · intro b; unfold W1 coalgTensor; dsimp only; rw [pairFst_pairIdx, pairSnd_pairIdx]
      split; exact haugC.1 _; rfl
    · intro a; unfold W1 coalgTensor; dsimp only; rw [pairFst_pairIdx, pairSnd_pairIdx]
      split; exact haugC.2 _; rfl
    · unfold cobarD2
      by_cases hDabc : pairSnd hD a = D.unitIdx ∧ pairSnd hD b = D.unitIdx ∧ pairSnd hD c = D.unitIdx
      · have hL : fpSum hp0 (fun x : Fin (C.dim * D.dim) => fpMul (W1 i x c) (redDelta hp1 (coalgTensor C D hD) x a b)) =
            fpSum hp0 (fun xc : Fin C.dim => fpMul (cocC i xc (pairFst c)) (redDelta hp1 C xc (pairFst a) (pairFst b))) := by
          rw [fpSum_pair hp0]
          apply fpSum_congr; intro xc
          rw [fpSum_single hp0 D.unitIdx]
          · simp only [W1, pairFst_pairIdx, pairSnd_pairIdx, hDabc.2.2, and_self, ↓reduceIte]
            rw [redDelta_tensor_std hC hDc hCeps hDeps, redDelta_std hC hCeps]
            by_cases hab : pairFst a = C.unitIdx ∨ pairFst b = C.unitIdx
            · have hab' : a = pairIdx C.unitIdx D.unitIdx ∨ b = pairIdx C.unitIdx D.unitIdx := by
                rcases hab with ha | hb
                · exact Or.inl (by rw [← pairIdx_eta hD a, ha, hDabc.1])
                · exact Or.inr (by rw [← pairIdx_eta hD b, hb, hDabc.2.1])
              rw [if_pos hab, if_pos hab']
            · have hab' : ¬ (a = pairIdx C.unitIdx D.unitIdx ∨ b = pairIdx C.unitIdx D.unitIdx) := by
                intro h; apply hab
                rcases h with ha | hb
                · exact Or.inl (by rw [ha, pairFst_pairIdx])
                · exact Or.inr (by rw [hb, pairFst_pairIdx])
              rw [if_neg hab, if_neg hab', pairFst_pairIdx, pairSnd_pairIdx, hDabc.1, hDabc.2.1,
                  hDc.2.1, if_pos ⟨rfl, rfl⟩, fpMul_one]
          · intro xd hxd; unfold W1; rw [pairSnd_pairIdx, if_neg (fun h => hxd h.1), fpZero_mul]
        have hR : fpSum hp0 (fun y : Fin (C.dim * D.dim) => fpMul (W1 i a y) (redDelta hp1 (coalgTensor C D hD) y b c)) =
            fpSum hp0 (fun yc : Fin C.dim => fpMul (cocC i (pairFst a) yc) (redDelta hp1 C yc (pairFst b) (pairFst c))) := by
          rw [fpSum_pair hp0]
          apply fpSum_congr; intro yc
          rw [fpSum_single hp0 D.unitIdx]
          · simp only [W1, pairFst_pairIdx, pairSnd_pairIdx, hDabc.1, and_self, ↓reduceIte]
            rw [redDelta_tensor_std hC hDc hCeps hDeps, redDelta_std hC hCeps]
            by_cases hbc : pairFst b = C.unitIdx ∨ pairFst c = C.unitIdx
            · have hbc' : b = pairIdx C.unitIdx D.unitIdx ∨ c = pairIdx C.unitIdx D.unitIdx := by
                rcases hbc with hb | hc
                · exact Or.inl (by rw [← pairIdx_eta hD b, hb, hDabc.2.1])
                · exact Or.inr (by rw [← pairIdx_eta hD c, hc, hDabc.2.2])
              rw [if_pos hbc, if_pos hbc']
            · have hbc' : ¬ (b = pairIdx C.unitIdx D.unitIdx ∨ c = pairIdx C.unitIdx D.unitIdx) := by
                intro h; apply hbc
                rcases h with hb | hc
                · exact Or.inl (by rw [hb, pairFst_pairIdx])
                · exact Or.inr (by rw [hc, pairFst_pairIdx])
              rw [if_neg hbc, if_neg hbc', pairFst_pairIdx, pairSnd_pairIdx, hDabc.2.1, hDabc.2.2,
                  hDc.2.1, if_pos ⟨rfl, rfl⟩, fpMul_one]
          · intro yd hyd; unfold W1; rw [pairSnd_pairIdx, if_neg (fun h => hyd h.2), fpZero_mul]
        exact (congrArg₂ fpSub hL hR).trans ((hcocC_coc i).2 (pairFst a) (pairFst b) (pairFst c))
      · have hL : fpSum hp0 (fun x : Fin (C.dim * D.dim) => fpMul (W1 i x c) (redDelta hp1 (coalgTensor C D hD) x a b)) = fpZero hp0 := by
          apply fpSum_eq_zero; intro x
          by_cases hx : pairSnd hD x = D.unitIdx ∧ pairSnd hD c = D.unitIdx
          · rw [redDelta_tensor_std hC hDc hCeps hDeps]
            split
            · rw [fpMul_zero]
            · rw [hx.1, hDc.2.1, if_neg (fun h => hDabc ⟨h.1, h.2, hx.2⟩), fpMul_zero, fpMul_zero]
          · simp only [W1, if_neg hx, fpZero_mul]
        have hR : fpSum hp0 (fun y : Fin (C.dim * D.dim) => fpMul (W1 i a y) (redDelta hp1 (coalgTensor C D hD) y b c)) = fpZero hp0 := by
          apply fpSum_eq_zero; intro y
          by_cases hy : pairSnd hD a = D.unitIdx ∧ pairSnd hD y = D.unitIdx
          · rw [redDelta_tensor_std hC hDc hCeps hDeps]
            split
            · rw [fpMul_zero]
            · rw [hy.2, hDc.2.1, if_neg (fun h => hDabc ⟨hy.1, h.1, h.2⟩), fpMul_zero, fpMul_zero]
          · simp only [W1, if_neg hy, fpZero_mul]
        exact (congrArg₂ fpSub hL hR).trans (fpSub_self hp0 _)
  have hW2_coc : ∀ j, IsCobar2Cocycle hp1 (coalgTensor C D hD) (W2 j) := by
    intro j
    have haugD := (inAug2_std_iff hDeps (cocD j)).mp (hcocD_coc j).1
    refine ⟨(inAug2_std_iff hCDeps (W2 j)).mpr ⟨?_, ?_⟩, fun (a b c : Fin (C.dim * D.dim)) => ?_⟩
    · intro b; unfold W2 coalgTensor; dsimp only; rw [pairFst_pairIdx, pairSnd_pairIdx]
      split; exact haugD.1 _; rfl
    · intro a; unfold W2 coalgTensor; dsimp only; rw [pairFst_pairIdx, pairSnd_pairIdx]
      split; exact haugD.2 _; rfl
    · unfold cobarD2
      by_cases hCabc : pairFst a = C.unitIdx ∧ pairFst b = C.unitIdx ∧ pairFst c = C.unitIdx
      · have hL : fpSum hp0 (fun x : Fin (C.dim * D.dim) => fpMul (W2 j x c) (redDelta hp1 (coalgTensor C D hD) x a b)) =
            fpSum hp0 (fun xd : Fin D.dim => fpMul (cocD j xd (pairSnd hD c)) (redDelta hp1 D xd (pairSnd hD a) (pairSnd hD b))) := by
          rw [fpSum_pair hp0, fpSum_single hp0 C.unitIdx]
          · apply fpSum_congr; intro xd
            simp only [W2, pairFst_pairIdx, pairSnd_pairIdx, hCabc.2.2, and_self, ↓reduceIte]
            rw [redDelta_tensor_std hC hDc hCeps hDeps, redDelta_std hDc hDeps]
            by_cases hab : pairSnd hD a = D.unitIdx ∨ pairSnd hD b = D.unitIdx
            · have hab' : a = pairIdx C.unitIdx D.unitIdx ∨ b = pairIdx C.unitIdx D.unitIdx := by
                rcases hab with ha | hb
                · exact Or.inl (by rw [← pairIdx_eta hD a, hCabc.1, ha])
                · exact Or.inr (by rw [← pairIdx_eta hD b, hCabc.2.1, hb])
              rw [if_pos hab, if_pos hab']
            · have hab' : ¬ (a = pairIdx C.unitIdx D.unitIdx ∨ b = pairIdx C.unitIdx D.unitIdx) := by
                intro h; apply hab
                rcases h with ha | hb
                · exact Or.inl (by rw [ha, pairSnd_pairIdx])
                · exact Or.inr (by rw [hb, pairSnd_pairIdx])
              rw [if_neg hab, if_neg hab', pairFst_pairIdx, pairSnd_pairIdx, hCabc.1, hCabc.2.1,
                  hC.2.1, if_pos ⟨rfl, rfl⟩, fpOne_mul]
          · intro xc hxc; apply fpSum_eq_zero; intro xd
            unfold W2; rw [pairFst_pairIdx, if_neg (fun h => hxc h.1), fpZero_mul]
        have hR : fpSum hp0 (fun y : Fin (C.dim * D.dim) => fpMul (W2 j a y) (redDelta hp1 (coalgTensor C D hD) y b c)) =
            fpSum hp0 (fun yd : Fin D.dim => fpMul (cocD j (pairSnd hD a) yd) (redDelta hp1 D yd (pairSnd hD b) (pairSnd hD c))) := by
          rw [fpSum_pair hp0, fpSum_single hp0 C.unitIdx]
          · apply fpSum_congr; intro yd
            simp only [W2, pairFst_pairIdx, pairSnd_pairIdx, hCabc.1, and_self, ↓reduceIte]
            rw [redDelta_tensor_std hC hDc hCeps hDeps, redDelta_std hDc hDeps]
            by_cases hbc : pairSnd hD b = D.unitIdx ∨ pairSnd hD c = D.unitIdx
            · have hbc' : b = pairIdx C.unitIdx D.unitIdx ∨ c = pairIdx C.unitIdx D.unitIdx := by
                rcases hbc with hb | hc
                · exact Or.inl (by rw [← pairIdx_eta hD b, hCabc.2.1, hb])
                · exact Or.inr (by rw [← pairIdx_eta hD c, hCabc.2.2, hc])
              rw [if_pos hbc, if_pos hbc']
            · have hbc' : ¬ (b = pairIdx C.unitIdx D.unitIdx ∨ c = pairIdx C.unitIdx D.unitIdx) := by
                intro h; apply hbc
                rcases h with hb | hc
                · exact Or.inl (by rw [hb, pairSnd_pairIdx])
                · exact Or.inr (by rw [hc, pairSnd_pairIdx])
              rw [if_neg hbc, if_neg hbc', pairFst_pairIdx, pairSnd_pairIdx, hCabc.2.1, hCabc.2.2,
                  hC.2.1, if_pos ⟨rfl, rfl⟩, fpOne_mul]
          · intro yc hyc; apply fpSum_eq_zero; intro yd
            unfold W2; rw [pairFst_pairIdx, if_neg (fun h => hyc h.2), fpZero_mul]
        exact (congrArg₂ fpSub hL hR).trans ((hcocD_coc j).2 (pairSnd hD a) (pairSnd hD b) (pairSnd hD c))
      · have hL : fpSum hp0 (fun x : Fin (C.dim * D.dim) => fpMul (W2 j x c) (redDelta hp1 (coalgTensor C D hD) x a b)) = fpZero hp0 := by
          apply fpSum_eq_zero; intro x
          by_cases hx : pairFst x = C.unitIdx ∧ pairFst c = C.unitIdx
          · rw [redDelta_tensor_std hC hDc hCeps hDeps]
            split
            · rw [fpMul_zero]
            · rw [hx.1, hC.2.1, if_neg (fun h => hCabc ⟨h.1, h.2, hx.2⟩), fpZero_mul, fpMul_zero]
          · simp only [W2, if_neg hx, fpZero_mul]
        have hR : fpSum hp0 (fun y : Fin (C.dim * D.dim) => fpMul (W2 j a y) (redDelta hp1 (coalgTensor C D hD) y b c)) = fpZero hp0 := by
          apply fpSum_eq_zero; intro y
          by_cases hy : pairFst a = C.unitIdx ∧ pairFst y = C.unitIdx
          · rw [redDelta_tensor_std hC hDc hCeps hDeps]
            split
            · rw [fpMul_zero]
            · rw [hy.2, hC.2.1, if_neg (fun h => hCabc ⟨hy.1, h.1, h.2⟩), fpZero_mul, fpMul_zero]
          · simp only [W2, if_neg hy, fpZero_mul]
        exact (congrArg₂ fpSub hL hR).trans (fpSub_self hp0 _)
  have hW3_coc : ∀ k, IsCobar2Cocycle hp1 (coalgTensor C D hD) (W3 k) := by
    intro k
    let r := pairFst k; let s := pairSnd hd2 k
    have hbCr0 : bC r C.unitIdx = fpZero hp0 := (inAug_std_iff hCeps _).mp (hbC_prim r).1
    have hbDs0 : bD s D.unitIdx = fpZero hp0 := (inAug_std_iff hDeps _).mp (hbD_prim s).1
    -- Helper: both (p⊗1)⊗(1⊗q) and (1⊗q)⊗(p⊗1) are killed by redDelta on both sides!
    have hkillC : ∀ (a b : Fin (C.dim * D.dim)),
        fpSum hp0 (fun x : Fin (C.dim * D.dim) =>
          fpMul (if pairSnd hD x = D.unitIdx then bC r (pairFst x) else fpZero hp0)
                (redDelta hp1 (coalgTensor C D hD) x a b)) = fpZero hp0 := by
      intro a b
      rw [fpSum_pair hp0]
      by_cases hDab : pairSnd hD a = D.unitIdx ∧ pairSnd hD b = D.unitIdx
      · by_cases hab : a = pairIdx C.unitIdx D.unitIdx ∨ b = pairIdx C.unitIdx D.unitIdx
        · apply fpSum_eq_zero; intro xc; apply fpSum_eq_zero; intro xd
          rw [redDelta_tensor_std hC hDc hCeps hDeps, if_pos hab, fpMul_zero]
        · have h1 : ∀ xc, fpSum hp0 (fun xd =>
              fpMul (if pairSnd hD (pairIdx xc xd) = D.unitIdx then bC r (pairFst (pairIdx xc xd)) else fpZero hp0)
                    (redDelta hp1 (coalgTensor C D hD) (pairIdx xc xd) a b)) =
              fpMul (bC r xc) (redDelta hp1 C xc (pairFst a) (pairFst b)) := by
            intro xc
            rw [fpSum_single hp0 D.unitIdx]
            · simp only [pairFst_pairIdx, pairSnd_pairIdx, ↓reduceIte]
              rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg hab, pairFst_pairIdx, pairSnd_pairIdx,
                  hDab.1, hDab.2, hDc.2.1, if_pos ⟨rfl, rfl⟩, fpMul_one, redDelta_std hC hCeps]
              have hne : ¬ (pairFst a = C.unitIdx ∨ pairFst b = C.unitIdx) := by
                intro h; apply hab
                rcases h with ha | hb
                · exact Or.inl (by rw [← pairIdx_eta hD a, ha, hDab.1])
                · exact Or.inr (by rw [← pairIdx_eta hD b, hb, hDab.2])
              rw [if_neg hne]
            · intro xd hxd; simp only [pairSnd_pairIdx, if_neg hxd, fpZero_mul]
          rw [fpSum_congr hp0 h1]
          exact (hbC_prim r).2 (pairFst a) (pairFst b)
      · apply fpSum_eq_zero; intro xc; apply fpSum_eq_zero; intro xd
        by_cases hxd : xd = D.unitIdx
        · rw [hxd, pairSnd_pairIdx, if_pos rfl, redDelta_tensor_std hC hDc hCeps hDeps]
          split
          · rw [fpMul_zero]
          · rw [pairSnd_pairIdx, hDc.2.1, if_neg hDab, fpMul_zero, fpMul_zero]
        · simp only [pairSnd_pairIdx, if_neg hxd, fpZero_mul]
    have hkillD : ∀ (a b : Fin (C.dim * D.dim)),
        fpSum hp0 (fun x : Fin (C.dim * D.dim) =>
          fpMul (if pairFst x = C.unitIdx then bD s (pairSnd hD x) else fpZero hp0)
                (redDelta hp1 (coalgTensor C D hD) x a b)) = fpZero hp0 := by
      intro a b
      rw [fpSum_pair hp0]
      by_cases hCab : pairFst a = C.unitIdx ∧ pairFst b = C.unitIdx
      · by_cases hab : a = pairIdx C.unitIdx D.unitIdx ∨ b = pairIdx C.unitIdx D.unitIdx
        · apply fpSum_eq_zero; intro xc; apply fpSum_eq_zero; intro xd
          rw [redDelta_tensor_std hC hDc hCeps hDeps, if_pos hab, fpMul_zero]
        · rw [fpSum_single hp0 C.unitIdx]
          · have h1 : ∀ xd,
                fpMul (if pairFst (pairIdx C.unitIdx xd) = C.unitIdx then bD s (pairSnd hD (pairIdx C.unitIdx xd)) else fpZero hp0)
                      (redDelta hp1 (coalgTensor C D hD) (pairIdx C.unitIdx xd) a b) =
                fpMul (bD s xd) (redDelta hp1 D xd (pairSnd hD a) (pairSnd hD b)) := by
              intro xd
              simp only [pairFst_pairIdx, pairSnd_pairIdx, ↓reduceIte]
              rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg hab, pairFst_pairIdx, pairSnd_pairIdx,
                  hCab.1, hCab.2, hC.2.1, if_pos ⟨rfl, rfl⟩, fpOne_mul, redDelta_std hDc hDeps]
              have hne : ¬ (pairSnd hD a = D.unitIdx ∨ pairSnd hD b = D.unitIdx) := by
                intro h; apply hab
                rcases h with ha | hb
                · exact Or.inl (by rw [← pairIdx_eta hD a, hCab.1, ha])
                · exact Or.inr (by rw [← pairIdx_eta hD b, hCab.2, hb])
              rw [if_neg hne]
            rw [fpSum_congr hp0 h1]
            exact (hbD_prim s).2 (pairSnd hD a) (pairSnd hD b)
          · intro xc hxc; apply fpSum_eq_zero; intro xd
            simp only [pairFst_pairIdx, if_neg hxc, fpZero_mul]
      · apply fpSum_eq_zero; intro xc; apply fpSum_eq_zero; intro xd
        by_cases hxc : xc = C.unitIdx
        · rw [hxc, pairFst_pairIdx, if_pos rfl, redDelta_tensor_std hC hDc hCeps hDeps]
          split
          · rw [fpMul_zero]
          · rw [pairFst_pairIdx, hC.2.1, if_neg hCab, fpZero_mul, fpMul_zero]
        · simp only [pairFst_pairIdx, if_neg hxc, fpZero_mul]
    refine ⟨(inAug2_std_iff hCDeps (W3 k)).mpr ⟨?_, ?_⟩, fun (a b c : Fin (C.dim * D.dim)) => ?_⟩
    · intro b; unfold W3 coalgTensor; dsimp only; rw [pairFst_pairIdx, pairSnd_pairIdx]
      have h1 : (if D.unitIdx = D.unitIdx ∧ pairFst b = C.unitIdx then fpMul (bC r C.unitIdx) (bD s (pairSnd hD b)) else fpZero hp0) = fpZero hp0 := by
        split; rw [hbCr0, fpZero_mul]; rfl
      have h2 : (if C.unitIdx = C.unitIdx ∧ pairSnd hD b = D.unitIdx then fpMul (bD s D.unitIdx) (bC r (pairFst b)) else fpZero hp0) = fpZero hp0 := by
        split; rw [hbDs0, fpZero_mul]; rfl
      rw [h1, h2, fpSub_self hp0]
    · intro a; unfold W3 coalgTensor; dsimp only; rw [pairFst_pairIdx, pairSnd_pairIdx]
      have h1 : (if pairSnd hD a = D.unitIdx ∧ C.unitIdx = C.unitIdx then fpMul (bC r (pairFst a)) (bD s D.unitIdx) else fpZero hp0) = fpZero hp0 := by
        split; rw [hbDs0, fpMul_zero]; rfl
      have h2 : (if pairFst a = C.unitIdx ∧ D.unitIdx = D.unitIdx then fpMul (bD s (pairSnd hD a)) (bC r C.unitIdx) else fpZero hp0) = fpZero hp0 := by
        split; rw [hbCr0, fpMul_zero]; rfl
      rw [h1, h2, fpSub_self hp0]
    · unfold cobarD2
      have hL : fpSum hp0 (fun x : Fin (C.dim * D.dim) => fpMul (W3 k x c) (redDelta hp1 (coalgTensor C D hD) x a b)) = fpZero hp0 := by
        have hsplit : ∀ x : Fin (C.dim * D.dim),
            fpMul (W3 k x c) (redDelta hp1 (coalgTensor C D hD) x a b) =
            fpSub
              (fpMul (if pairFst c = C.unitIdx then bD s (pairSnd hD c) else fpZero hp0)
                (fpMul (if pairSnd hD x = D.unitIdx then bC r (pairFst x) else fpZero hp0) (redDelta hp1 (coalgTensor C D hD) x a b)))
              (fpMul (if pairSnd hD c = D.unitIdx then bC r (pairFst c) else fpZero hp0)
                (fpMul (if pairFst x = C.unitIdx then bD s (pairSnd hD x) else fpZero hp0) (redDelta hp1 (coalgTensor C D hD) x a b))) := by
          intro x; unfold W3; dsimp only [r, s]
          rw [fpSub_mul hp0]
          congr 1
          · by_cases h1 : pairFst c = C.unitIdx
            · by_cases h2 : pairSnd hD x = D.unitIdx
              · rw [if_pos ⟨h2, h1⟩, if_pos h1, if_pos h2, ← fpMul_assoc, fpMul_comm (bD s (pairSnd hD c))]
              · rw [if_neg (fun h => h2 h.1), if_pos h1, if_neg h2, fpZero_mul, fpMul_zero]
            · rw [if_neg (fun h => h1 h.2), if_neg h1, fpZero_mul, fpZero_mul]
          · by_cases h1 : pairSnd hD c = D.unitIdx
            · by_cases h2 : pairFst x = C.unitIdx
              · rw [if_pos ⟨h2, h1⟩, if_pos h1, if_pos h2, ← fpMul_assoc, fpMul_comm (bC r (pairFst c))]
              · rw [if_neg (fun h => h2 h.1), if_pos h1, if_neg h2, fpZero_mul, fpMul_zero]
            · rw [if_neg (fun h => h1 h.2), if_neg h1, fpZero_mul, fpZero_mul]
        rw [fpSum_congr hp0 hsplit, fpSum_sub, fpSum_mul_left, fpSum_mul_left, hkillC a b, hkillD a b,
            fpMul_zero, fpMul_zero, fpSub_self hp0]
      have hR : fpSum hp0 (fun y : Fin (C.dim * D.dim) => fpMul (W3 k a y) (redDelta hp1 (coalgTensor C D hD) y b c)) = fpZero hp0 := by
        have hsplit : ∀ y : Fin (C.dim * D.dim),
            fpMul (W3 k a y) (redDelta hp1 (coalgTensor C D hD) y b c) =
            fpSub
              (fpMul (if pairSnd hD a = D.unitIdx then bC r (pairFst a) else fpZero hp0)
                (fpMul (if pairFst y = C.unitIdx then bD s (pairSnd hD y) else fpZero hp0) (redDelta hp1 (coalgTensor C D hD) y b c)))
              (fpMul (if pairFst a = C.unitIdx then bD s (pairSnd hD a) else fpZero hp0)
                (fpMul (if pairSnd hD y = D.unitIdx then bC r (pairFst y) else fpZero hp0) (redDelta hp1 (coalgTensor C D hD) y b c))) := by
          intro y; unfold W3; dsimp only [r, s]
          rw [fpSub_mul hp0]
          congr 1
          · by_cases h1 : pairSnd hD a = D.unitIdx
            · by_cases h2 : pairFst y = C.unitIdx
              · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, fpMul_assoc]
              · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2, fpZero_mul, fpMul_zero]
            · rw [if_neg (fun h => h1 h.1), if_neg h1, fpZero_mul, fpZero_mul]
          · by_cases h1 : pairFst a = C.unitIdx
            · by_cases h2 : pairSnd hD y = D.unitIdx
              · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, fpMul_assoc]
              · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2, fpZero_mul, fpMul_zero]
            · rw [if_neg (fun h => h1 h.1), if_neg h1, fpZero_mul, fpZero_mul]
        rw [fpSum_congr hp0 hsplit, fpSum_sub, fpSum_mul_left, fpSum_mul_left, hkillD b c, hkillC b c,
            fpMul_zero, fpMul_zero, fpSub_self hp0]
      exact (congrArg₂ fpSub hL hR).trans (fpSub_self hp0 _)
  refine ⟨coc, ?_, ?_⟩
  · intro idx
    unfold coc
    by_cases h1 : idx.val < e1
    · rw [dif_pos h1]; exact hW1_coc ⟨idx.val, h1⟩
    · rw [dif_neg h1]
      by_cases h2 : idx.val < e1 + e2
      · rw [dif_pos h2]; exact hW2_coc ⟨idx.val - e1, by omega⟩
      · rw [dif_neg h2]; exact hW3_coc ⟨idx.val - (e1 + e2), by omega⟩
  · intro c ⟨v, hv_aug, hv_eq⟩
    let c1 : Fin e1 → Fin p := fun i => c ⟨i.val, by omega⟩
    let c2 : Fin e2 → Fin p := fun j => c ⟨e1 + j.val, by omega⟩
    let c3 : Fin (d1 * d2) → Fin p := fun k => c ⟨e1 + e2 + k.val, by omega⟩
    have hsum_split : ∀ a b : Fin (C.dim * D.dim),
        fpSum hp0 (fun idx => fpMul (c idx) (coc idx a b)) =
        fpAdd (fpAdd (fpSum hp0 (fun i => fpMul (c1 i) (W1 i a b)))
                     (fpSum hp0 (fun j => fpMul (c2 j) (W2 j a b))))
              (fpSum hp0 (fun k => fpMul (c3 k) (W3 k a b))) := by
      intro a b
      rw [fpSum_add_idx, fpSum_add_idx]
      congr 1
      · congr 1
        · apply fpSum_congr; intro i
          dsimp only [coc, c1]; rw [dif_pos i.isLt]
        · apply fpSum_congr; intro j
          have hn1 : ¬ (e1 + j.val < e1) := by omega
          have h2 : e1 + j.val < e1 + e2 := by omega
          dsimp only [coc, c2]; rw [dif_neg hn1, dif_pos h2]
          congr 2; apply Fin.ext; dsimp only; omega
      · apply fpSum_congr; intro k
        have hn1 : ¬ (e1 + e2 + k.val < e1) := by omega
        have hn2 : ¬ (e1 + e2 + k.val < e1 + e2) := by omega
        dsimp only [coc, c3]; rw [dif_neg hn1, dif_neg hn2]
        congr 2; apply Fin.ext; dsimp only; omega
    have hc1_zero : ∀ i, c1 i = fpZero hp0 := by
      apply hcocC_ind c1
      refine ⟨fun mc => v (pairIdx mc D.unitIdx), ?_, fun a1 b1 => ?_⟩
      · rw [inAug_std_iff hCeps]; exact (inAug_std_iff hCDeps v).mp hv_aug
      · have h := (hv_eq (pairIdx a1 D.unitIdx) (pairIdx b1 D.unitIdx)).trans (hsum_split (pairIdx a1 D.unitIdx) (pairIdx b1 D.unitIdx))
        have hW2_0 : fpSum hp0 (fun j => fpMul (c2 j) (W2 j (pairIdx a1 D.unitIdx) (pairIdx b1 D.unitIdx))) = fpZero hp0 := by
          apply fpSum_eq_zero; intro j
          simp only [W2, pairFst_pairIdx, pairSnd_pairIdx]
          split
          · rw [((inAug2_std_iff hDeps _).mp (hcocD_coc j).1).1, fpMul_zero]
          · rw [fpMul_zero]
        have hW3_0 : fpSum hp0 (fun k => fpMul (c3 k) (W3 k (pairIdx a1 D.unitIdx) (pairIdx b1 D.unitIdx))) = fpZero hp0 := by
          apply fpSum_eq_zero; intro k
          simp only [W3, pairFst_pairIdx, pairSnd_pairIdx]
          have ht1 : (if True ∧ b1 = C.unitIdx then fpMul (bC (pairFst k) a1) (bD (pairSnd hd2 k) D.unitIdx) else fpZero hp0) = fpZero hp0 := by
            split; rw [(inAug_std_iff hDeps _).mp (hbD_prim _).1, fpMul_zero]; rfl
          have ht2 : (if a1 = C.unitIdx ∧ True then fpMul (bD (pairSnd hd2 k) D.unitIdx) (bC (pairFst k) b1) else fpZero hp0) = fpZero hp0 := by
            split; rw [(inAug_std_iff hDeps _).mp (hbD_prim _).1, fpZero_mul]; rfl
          rw [ht1, ht2, fpSub_self hp0, fpMul_zero]
        rw [hW2_0, hW3_0, fpAdd_zero, fpAdd_zero] at h
        have hW1_eq : fpSum hp0 (fun i => fpMul (c1 i) (W1 i (pairIdx a1 D.unitIdx) (pairIdx b1 D.unitIdx))) =
            fpSum hp0 (fun i => fpMul (c1 i) (cocC i a1 b1)) := by
          apply fpSum_congr; intro i
          simp only [W1, pairFst_pairIdx, pairSnd_pairIdx, and_self, ↓reduceIte]
        rw [hW1_eq] at h
        have hcd : fpSum hp0 (fun m : Fin (C.dim * D.dim) => fpMul (v m) (redDelta hp1 (coalgTensor C D hD) m (pairIdx a1 D.unitIdx) (pairIdx b1 D.unitIdx))) =
            fpSum hp0 (fun mc : Fin C.dim => fpMul (v (pairIdx mc D.unitIdx)) (redDelta hp1 C mc a1 b1)) := by
          rw [fpSum_pair hp0]
          apply fpSum_congr; intro mc
          by_cases hab : a1 = C.unitIdx ∨ b1 = C.unitIdx
          · have hab' : pairIdx a1 D.unitIdx = pairIdx C.unitIdx D.unitIdx ∨ pairIdx b1 D.unitIdx = pairIdx C.unitIdx D.unitIdx := by
              rcases hab with ha | hb
              · exact Or.inl (by rw [ha])
              · exact Or.inr (by rw [hb])
            rw [redDelta_std hC hCeps, if_pos hab, fpMul_zero]
            apply fpSum_eq_zero; intro md
            rw [redDelta_tensor_std hC hDc hCeps hDeps, if_pos hab', fpMul_zero]
          · have hab' : ¬ (pairIdx a1 D.unitIdx = pairIdx C.unitIdx D.unitIdx ∨ pairIdx b1 D.unitIdx = pairIdx C.unitIdx D.unitIdx) := by
              intro hor; apply hab
              rcases hor with ha | hb
              · exact Or.inl (pairIdx_inj ha).1
              · exact Or.inr (pairIdx_inj hb).1
            rw [fpSum_single hp0 D.unitIdx]
            · rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg hab', redDelta_std hC hCeps, if_neg hab,
                  pairFst_pairIdx, pairFst_pairIdx, pairFst_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx,
                  delta_unit_right_std hDc hDeps, if_pos rfl, fpMul_one]
            · intro md hmd
              rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg hab',
                  pairSnd_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx,
                  delta_unit_right_std hDc hDeps, if_neg hmd, fpMul_zero, fpMul_zero]
        exact hcd.symm.trans h
    have hc2_zero : ∀ j, c2 j = fpZero hp0 := by
      apply hcocD_ind c2
      refine ⟨fun md => v (pairIdx C.unitIdx md), ?_, fun a2 b2 => ?_⟩
      · rw [inAug_std_iff hDeps]; exact (inAug_std_iff hCDeps v).mp hv_aug
      · have h := (hv_eq (pairIdx C.unitIdx a2) (pairIdx C.unitIdx b2)).trans (hsum_split (pairIdx C.unitIdx a2) (pairIdx C.unitIdx b2))
        have hW1_0 : fpSum hp0 (fun i => fpMul (c1 i) (W1 i (pairIdx C.unitIdx a2) (pairIdx C.unitIdx b2))) = fpZero hp0 := by
          apply fpSum_eq_zero; intro i; rw [hc1_zero i, fpZero_mul]
        have hW3_0 : fpSum hp0 (fun k => fpMul (c3 k) (W3 k (pairIdx C.unitIdx a2) (pairIdx C.unitIdx b2))) = fpZero hp0 := by
          apply fpSum_eq_zero; intro k
          simp only [W3, pairFst_pairIdx, pairSnd_pairIdx]
          have ht1 : (if a2 = D.unitIdx ∧ True then fpMul (bC (pairFst k) C.unitIdx) (bD (pairSnd hd2 k) b2) else fpZero hp0) = fpZero hp0 := by
            split; rw [(inAug_std_iff hCeps _).mp (hbC_prim _).1, fpZero_mul]; rfl
          have ht2 : (if True ∧ b2 = D.unitIdx then fpMul (bD (pairSnd hd2 k) a2) (bC (pairFst k) C.unitIdx) else fpZero hp0) = fpZero hp0 := by
            split; rw [(inAug_std_iff hCeps _).mp (hbC_prim _).1, fpMul_zero]; rfl
          rw [ht1, ht2, fpSub_self hp0, fpMul_zero]
        rw [hW1_0, hW3_0, fpZero_add, fpAdd_zero] at h
        have hW2_eq : fpSum hp0 (fun j => fpMul (c2 j) (W2 j (pairIdx C.unitIdx a2) (pairIdx C.unitIdx b2))) =
            fpSum hp0 (fun j => fpMul (c2 j) (cocD j a2 b2)) := by
          apply fpSum_congr; intro j
          simp only [W2, pairFst_pairIdx, pairSnd_pairIdx, and_self, ↓reduceIte]
        rw [hW2_eq] at h
        have hcd : fpSum hp0 (fun m : Fin (C.dim * D.dim) => fpMul (v m) (redDelta hp1 (coalgTensor C D hD) m (pairIdx C.unitIdx a2) (pairIdx C.unitIdx b2))) =
            fpSum hp0 (fun md : Fin D.dim => fpMul (v (pairIdx C.unitIdx md)) (redDelta hp1 D md a2 b2)) := by
          rw [fpSum_pair hp0, fpSum_single hp0 C.unitIdx]
          · apply fpSum_congr; intro md
            by_cases hab : a2 = D.unitIdx ∨ b2 = D.unitIdx
            · have hab' : pairIdx C.unitIdx a2 = pairIdx C.unitIdx D.unitIdx ∨ pairIdx C.unitIdx b2 = pairIdx C.unitIdx D.unitIdx := by
                rcases hab with ha | hb
                · exact Or.inl (by rw [ha])
                · exact Or.inr (by rw [hb])
              rw [redDelta_std hDc hDeps, if_pos hab, redDelta_tensor_std hC hDc hCeps hDeps, if_pos hab']
            · have hab' : ¬ (pairIdx C.unitIdx a2 = pairIdx C.unitIdx D.unitIdx ∨ pairIdx C.unitIdx b2 = pairIdx C.unitIdx D.unitIdx) := by
                intro hor; apply hab
                rcases hor with ha | hb
                · exact Or.inl (pairIdx_inj ha).2
                · exact Or.inr (pairIdx_inj hb).2
              rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg hab', redDelta_std hDc hDeps, if_neg hab,
                  pairFst_pairIdx, pairFst_pairIdx, pairFst_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx,
                  delta_unit_right_std hC hCeps, if_pos rfl, fpOne_mul]
          · intro mc hmc; apply fpSum_eq_zero; intro md
            rw [redDelta_tensor_std hC hDc hCeps hDeps]
            split
            · rw [fpMul_zero]
            · rw [pairFst_pairIdx, pairFst_pairIdx, pairFst_pairIdx, delta_unit_right_std hC hCeps, if_neg hmc,
                  fpZero_mul, fpMul_zero]
        exact hcd.symm.trans h
    have hbilin : ∀ (a1 : Fin C.dim) (b2 : Fin D.dim),
        fpSum hp0 (fun k => fpMul (c3 k) (fpMul (bC (pairFst k) a1) (bD (pairSnd hd2 k) b2))) = fpZero hp0 := by
      intro a1 b2
      by_cases ha1 : a1 = C.unitIdx
      · apply fpSum_eq_zero; intro k; rw [ha1, (inAug_std_iff hCeps _).mp (hbC_prim _).1, fpZero_mul, fpMul_zero]
      · by_cases hb2 : b2 = D.unitIdx
        · apply fpSum_eq_zero; intro k; rw [hb2, (inAug_std_iff hDeps _).mp (hbD_prim _).1, fpMul_zero, fpMul_zero]
        · have h1 := hv_eq (pairIdx a1 D.unitIdx) (pairIdx C.unitIdx b2)
          have h2 := hv_eq (pairIdx C.unitIdx b2) (pairIdx a1 D.unitIdx)
          have hne1 : pairIdx a1 D.unitIdx ≠ pairIdx C.unitIdx D.unitIdx := fun h => ha1 (pairIdx_inj h).1
          have hne2 : pairIdx C.unitIdx b2 ≠ pairIdx C.unitIdx D.unitIdx := fun h => hb2 (pairIdx_inj h).2
          have hd1 : cobarD1 hp1 (coalgTensor C D hD) v (pairIdx a1 D.unitIdx) (pairIdx C.unitIdx b2) = v (pairIdx a1 b2) := by
            unfold cobarD1
            have hs : fpSum hp0 (fun m : Fin (C.dim * D.dim) => fpMul (v m) (redDelta hp1 (coalgTensor C D hD) m (pairIdx a1 D.unitIdx) (pairIdx C.unitIdx b2))) = v (pairIdx a1 b2) := by
              rw [fpSum_pair hp0, fpSum_single hp0 a1]
              · rw [fpSum_single hp0 b2]
                · rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg (fun h => h.elim hne1 hne2),
                      pairFst_pairIdx, pairFst_pairIdx, pairFst_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx,
                      delta_unit_right_std hC hCeps, delta_unit_left_std hDc hDeps,
                      if_pos rfl, if_pos rfl, fpMul_one, fpMul_one]
                · intro md hmd
                  rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg (fun h => h.elim hne1 hne2),
                      pairSnd_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx,
                      delta_unit_left_std hDc hDeps, if_neg hmd, fpMul_zero, fpMul_zero]
              · intro mc hmc; apply fpSum_eq_zero; intro md
                rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg (fun h => h.elim hne1 hne2),
                    pairFst_pairIdx, pairFst_pairIdx, pairFst_pairIdx,
                    delta_unit_right_std hC hCeps, if_neg hmc, fpZero_mul, fpMul_zero]
            exact hs
          have hd2' : cobarD1 hp1 (coalgTensor C D hD) v (pairIdx C.unitIdx b2) (pairIdx a1 D.unitIdx) = v (pairIdx a1 b2) := by
            unfold cobarD1
            have hs : fpSum hp0 (fun m : Fin (C.dim * D.dim) => fpMul (v m) (redDelta hp1 (coalgTensor C D hD) m (pairIdx C.unitIdx b2) (pairIdx a1 D.unitIdx))) = v (pairIdx a1 b2) := by
              rw [fpSum_pair hp0, fpSum_single hp0 a1]
              · rw [fpSum_single hp0 b2]
                · rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg (fun h => h.elim hne2 hne1),
                      pairFst_pairIdx, pairFst_pairIdx, pairFst_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx,
                      delta_unit_left_std hC hCeps, delta_unit_right_std hDc hDeps,
                      if_pos rfl, if_pos rfl, fpMul_one, fpMul_one]
                · intro md hmd
                  rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg (fun h => h.elim hne2 hne1),
                      pairSnd_pairIdx, pairSnd_pairIdx, pairSnd_pairIdx,
                      delta_unit_right_std hDc hDeps, if_neg hmd, fpMul_zero, fpMul_zero]
              · intro mc hmc; apply fpSum_eq_zero; intro md
                rw [redDelta_tensor_std hC hDc hCeps hDeps, if_neg (fun h => h.elim hne2 hne1),
                    pairFst_pairIdx, pairFst_pairIdx, pairFst_pairIdx,
                    delta_unit_left_std hC hCeps, if_neg hmc, fpZero_mul, fpMul_zero]
            exact hs
          have heq := ((hd1.symm.trans h1).trans (hsum_split _ _)).symm.trans ((hd2'.symm.trans h2).trans (hsum_split _ _))
          have hz1 : ∀ x y, fpSum hp0 (fun i => fpMul (c1 i) (W1 i x y)) = fpZero hp0 :=
            fun x y => fpSum_eq_zero hp0 (fun i => by rw [hc1_zero i, fpZero_mul])
          have hz2 : ∀ x y, fpSum hp0 (fun j => fpMul (c2 j) (W2 j x y)) = fpZero hp0 :=
            fun x y => fpSum_eq_zero hp0 (fun j => by rw [hc2_zero j, fpZero_mul])
          rw [hz1, hz2, hz1, hz2, fpAdd_zero, fpZero_add, fpZero_add] at heq
          let S := fpSum hp0 (fun k => fpMul (c3 k) (fpMul (bC (pairFst k) a1) (bD (pairSnd hd2 k) b2)))
          have hL_eq : fpSum hp0 (fun k => fpMul (c3 k) (W3 k (pairIdx a1 D.unitIdx) (pairIdx C.unitIdx b2))) = S := by
            apply fpSum_congr; intro k
            simp only [W3, pairFst_pairIdx, pairSnd_pairIdx]; rw [if_pos ⟨trivial, trivial⟩, if_neg (fun h => ha1 h.1), fpSub_zero]
          have hR_eq : fpSum hp0 (fun k => fpMul (c3 k) (W3 k (pairIdx C.unitIdx b2) (pairIdx a1 D.unitIdx))) = fpNeg S := by
            rw [← fpSum_neg]
            apply fpSum_congr; intro k
            simp only [W3, pairFst_pairIdx, pairSnd_pairIdx]; rw [if_neg (fun h => hb2 h.1), if_pos ⟨trivial, trivial⟩]
            unfold fpSub; rw [fpZero_add, fpMul_neg hp0, fpMul_comm (bD (pairSnd hd2 k) b2)]
          rw [hL_eq, hR_eq] at heq
          have h2S : fpMul (fpOfNat hp0 2) S = fpZero hp0 := by
            have hadd : fpAdd S S = fpZero hp0 := by
              calc fpAdd S S = fpAdd S (fpNeg S) := by rw [← heq]
                _ = fpZero hp0 := fpAdd_neg hp0 S
            have h2 : fpMul (fpOfNat hp0 2) S = fpAdd S S := by
              apply Fin.ext; simp only [fpMul, fpOfNat, fpAdd]
              have hp2 : 2 < p := Nat.lt_of_lt_of_le (by decide) hp.1
              rw [Nat.mod_eq_of_lt hp2, Nat.two_mul]
            rw [h2]; exact hadd
          cases fpMul_eq_zero_iff hp _ _ h2S with
          | inl h2z =>
            exfalso; have hv := congrArg Fin.val h2z
            have hp2 : 2 < p := Nat.lt_of_lt_of_le (by decide) hp.1
            simp only [fpOfNat, fpZero, Nat.mod_eq_of_lt hp2] at hv; omega
          | inr hSz => exact hSz
    have hc3_zero : ∀ k, c3 k = fpZero hp0 := by
      have hinner : ∀ (r : Fin d1) (b2 : Fin D.dim),
          fpSum hp0 (fun s : Fin d2 => fpMul (c3 (pairIdx r s)) (bD s b2)) = fpZero hp0 := by
        intro r b2
        have hC_ind : ∀ r : Fin d1, fpSum hp0 (fun s : Fin d2 => fpMul (c3 (pairIdx r s)) (bD s b2)) = fpZero hp0 := by
          apply hbC_ind
          intro a1
          have h := hbilin a1 b2
          rw [fpSum_pair hp0] at h
          rw [← h]
          apply fpSum_congr; intro r'
          rw [← fpSum_mul_right]
          apply fpSum_congr; intro s'
          rw [pairFst_pairIdx, pairSnd_pairIdx, fpMul_assoc, fpMul_comm (bD s' b2) (bC r' a1)]
        exact hC_ind r
      intro k
      have hk := hbD_ind (fun s => c3 (pairIdx (pairFst k) s)) (hinner (pairFst k)) (pairSnd hd2 k)
      rw [pairIdx_eta hd2 k] at hk; exact hk
    intro idx
    by_cases h1 : idx.val < e1
    · exact hc1_zero ⟨idx.val, h1⟩
    · by_cases h2 : idx.val < e1 + e2
      · have heq : (⟨e1 + (idx.val - e1), by omega⟩ : Fin (e1 + e2 + d1 * d2)) = idx := Fin.ext (by dsimp only; omega)
        have h := hc2_zero ⟨idx.val - e1, by omega⟩
        dsimp only [c2] at h; rw [heq] at h; exact h
      · have heq : (⟨e1 + e2 + (idx.val - (e1 + e2)), by omega⟩ : Fin (e1 + e2 + d1 * d2)) = idx := Fin.ext (by dsimp only; omega)
        have h := hc3_zero ⟨idx.val - (e1 + e2), by omega⟩
        dsimp only [c3] at h; rw [heq] at h; exact h

/-! ## Part 3: Dual Algebra `B(3)`, Central Extension, and `dim Ext²(B*(3)) ≤ 13` -/

private theorem isOddPrime_3 : IsOddPrime 3 :=
  ⟨by decide, by decide, fun d hd1 hd2 => by
    have hd : d = 2 := by omega
    rw [hd]; decide⟩

private abbrev hp3_0 : 0 < 3 := by decide
private abbrev hp3_1 : 1 < 3 := by decide
private abbrev h9_0 : 0 < 3 * 3 := by decide
private abbrev B3 : RawCoalg 3 := BStar 3 isOddPrime_3
private abbrev Vec729 := Fin B3.dim → Fin 3

private def idx9 (i j k : Fin 9) : Fin B3.dim :=
  monIdx (N := 3 * 3) i j k

private theorem monI_idx9 (i j k : Fin 9) : (monI (idx9 i j k)).val = i.val := by
  unfold idx9; rw [monI_monIdx]

private theorem monJ_idx9 (i j k : Fin 9) : (monJ h9_0 (idx9 i j k)).val = j.val := by
  unfold idx9; rw [monJ_monIdx]

private theorem monK_idx9 (i j k : Fin 9) : (monK h9_0 (idx9 i j k)).val = k.val := by
  unfold idx9; rw [monK_monIdx]

private def eIdx (a : Fin B3.dim) : Vec729 :=
  fun m => if m = a then fpOne hp3_1 else fpZero hp3_0

private def eB (i j k : Fin 9) : Vec729 := eIdx (idx9 i j k)
private def vZero : Vec729 := fun _ => fpZero hp3_0
private def vAdd (u v : Vec729) : Vec729 := fun m => fpAdd (u m) (v m)
private def vSub (u v : Vec729) : Vec729 := fun m => fpSub (u m) (v m)
private def vSmul (c : Fin 3) (u : Vec729) : Vec729 := fun m => fpMul c (u m)
private def vUnit : Vec729 := eIdx B3.unitIdx

private def vMul (u v : Vec729) : Vec729 :=
  fun m => fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (u a) (v b)) (B3.delta m a b)))

private def vComm (u v : Vec729) : Vec729 := vSub (vMul u v) (vMul v u)

private theorem vMul_eIdx (a b m : Fin B3.dim) :
    vMul (eIdx a) (eIdx b) m = B3.delta m a b := by
  unfold vMul eIdx
  rw [fpSum_single hp3_0 a]
  · rw [fpSum_single hp3_0 b]
    · simp only [↓reduceIte, fpMul_one, fpOne_mul]
    · intro b' hb'; simp only [if_neg hb', fpMul_zero, fpZero_mul]
  · intro a' ha'
    apply fpSum_eq_zero; intro b'
    simp only [if_neg ha', fpZero_mul]

private theorem vMul_add_left (u1 u2 v : Vec729) :
    vMul (vAdd u1 u2) v = vAdd (vMul u1 v) (vMul u2 v) := by
  funext m; unfold vMul vAdd
  rw [← fpSum_add]
  apply fpSum_congr; intro a
  rw [← fpSum_add]
  apply fpSum_congr; intro b
  rw [fpAdd_mul, fpAdd_mul]

private theorem vMul_add_right (u v1 v2 : Vec729) :
    vMul u (vAdd v1 v2) = vAdd (vMul u v1) (vMul u v2) := by
  funext m; unfold vMul vAdd
  rw [← fpSum_add]
  apply fpSum_congr; intro a
  rw [← fpSum_add]
  apply fpSum_congr; intro b
  rw [fpMul_add, fpAdd_mul]

private theorem vMul_smul_left (c : Fin 3) (u v : Vec729) :
    vMul (vSmul c u) v = vSmul c (vMul u v) := by
  funext m; unfold vMul vSmul
  rw [← fpSum_mul_left]
  apply fpSum_congr; intro a
  rw [← fpSum_mul_left]
  apply fpSum_congr; intro b
  rw [fpMul_assoc c, fpMul_assoc c]

private theorem vMul_smul_right (c : Fin 3) (u v : Vec729) :
    vMul u (vSmul c v) = vSmul c (vMul u v) := by
  funext m; unfold vMul vSmul
  rw [← fpSum_mul_left]
  apply fpSum_congr; intro a
  rw [← fpSum_mul_left]
  apply fpSum_congr; intro b
  rw [← fpMul_assoc (u a), fpMul_comm (u a) c, fpMul_assoc c, fpMul_assoc c]

private theorem vMul_unit_coord (u v : Vec729) :
    vMul u v B3.unitIdx = fpMul (u B3.unitIdx) (v B3.unitIdx) := by
  have hB3 : IsCoalg hp3_1 B3 := heisenbergCoalg_isCoalg hp3_1 h9_0 (isPPowerLike_sq isOddPrime_3)
  unfold vMul
  rw [fpSum_single hp3_0 B3.unitIdx]
  · rw [fpSum_single hp3_0 B3.unitIdx]
    · rw [hB3.2.1, if_pos ⟨rfl, rfl⟩, fpMul_one]
    · intro b hb; rw [hB3.2.1, if_neg (fun h => hb h.2), fpMul_zero]
  · intro a ha
    apply fpSum_eq_zero; intro b
    rw [hB3.2.1, if_neg (fun h => ha h.1), fpMul_zero]

private theorem vMul_one_left (v : Vec729) : vMul vUnit v = v := by
  have hB3 : IsCoalg hp3_1 B3 := heisenbergCoalg_isCoalg hp3_1 h9_0 (isPPowerLike_sq isOddPrime_3)
  have hEps : HasStdEps hp3_1 B3 := heisenbergCoalg_hasStdEps hp3_1 h9_0
  funext m; unfold vMul vUnit eIdx
  rw [fpSum_single hp3_0 B3.unitIdx]
  · simp only [↓reduceIte, fpOne_mul]
    rw [fpSum_single hp3_0 m]
    · rw [delta_unit_left_std hB3 hEps, if_pos rfl, fpMul_one]
    · intro b hb; rw [delta_unit_left_std hB3 hEps, if_neg (fun h => hb h.symm), fpMul_zero]
  · intro a ha; apply fpSum_eq_zero; intro b; simp only [if_neg ha, fpZero_mul]

private theorem vMul_one_right (u : Vec729) : vMul u vUnit = u := by
  have hB3 : IsCoalg hp3_1 B3 := heisenbergCoalg_isCoalg hp3_1 h9_0 (isPPowerLike_sq isOddPrime_3)
  have hEps : HasStdEps hp3_1 B3 := heisenbergCoalg_hasStdEps hp3_1 h9_0
  funext m; unfold vMul vUnit eIdx
  rw [fpSum_single hp3_0 m]
  · rw [fpSum_single hp3_0 B3.unitIdx]
    · simp only [↓reduceIte, fpMul_one, delta_unit_right_std hB3 hEps]
    · intro b hb; simp only [if_neg hb, fpMul_zero, fpZero_mul]
  · intro a ha; rw [fpSum_single hp3_0 B3.unitIdx]
    · rw [if_pos rfl, fpMul_one, delta_unit_right_std hB3 hEps, if_neg (fun h => ha (Eq.symm h)), fpMul_zero]
    · intro b hb; simp only [if_neg hb, fpMul_zero, fpZero_mul]

private theorem vMul_assoc (u v w : Vec729) :
    vMul (vMul u v) w = vMul u (vMul v w) := by
  have hB3 : IsCoalg hp3_1 B3 := heisenbergCoalg_isCoalg hp3_1 h9_0 (isPPowerLike_sq isOddPrime_3)
  funext m; unfold vMul
  -- Expand LHS to triple sum over a, b, c with coefficient ∑_x Δ(m; x, c) Δ(x; a, b)
  have hL : fpSum hp3_0 (fun x => fpSum hp3_0 (fun c =>
      fpMul (fpMul (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (u a) (v b)) (B3.delta x a b)))) (w c))
            (B3.delta m x c))) =
      fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpSum hp3_0 (fun c =>
        fpMul (fpMul (fpMul (u a) (v b)) (w c))
              (fpSum hp3_0 (fun x => fpMul (B3.delta m x c) (B3.delta x a b)))))) := by
    have h1 : ∀ x, fpSum hp3_0 (fun c =>
        fpMul (fpMul (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (u a) (v b)) (B3.delta x a b)))) (w c))
              (B3.delta m x c)) =
        fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpSum hp3_0 (fun c =>
          fpMul (fpMul (fpMul (u a) (v b)) (w c)) (fpMul (B3.delta m x c) (B3.delta x a b))))) := by
      intro x
      have h1a : ∀ c, fpMul (fpMul (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (u a) (v b)) (B3.delta x a b)))) (w c)) (B3.delta m x c) =
          fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (fpMul (u a) (v b)) (w c)) (fpMul (B3.delta m x c) (B3.delta x a b)))) := by
        intro c
        rw [fpMul_assoc, ← fpSum_mul_right]
        apply fpSum_congr; intro a
        rw [← fpSum_mul_right]
        apply fpSum_congr; intro b
        rw [fpMul_assoc (fpMul (u a) (v b)), fpMul_comm (B3.delta x a b) (fpMul (w c) (B3.delta m x c)),
            fpMul_assoc (w c), ← fpMul_assoc (fpMul (u a) (v b)), fpMul_comm (B3.delta m x c) (B3.delta x a b)]
      rw [fpSum_congr hp3_0 h1a, fpSum_swap hp3_0]
      apply fpSum_congr; intro a
      rw [fpSum_swap hp3_0]
    rw [fpSum_congr hp3_0 h1, fpSum_swap hp3_0]
    apply fpSum_congr; intro a
    rw [fpSum_swap hp3_0]
    apply fpSum_congr; intro b
    rw [fpSum_swap hp3_0]
    apply fpSum_congr; intro c
    rw [fpSum_mul_left]
  have hR : fpSum hp3_0 (fun a => fpSum hp3_0 (fun y =>
      fpMul (fpMul (u a) (fpSum hp3_0 (fun b => fpSum hp3_0 (fun c => fpMul (fpMul (v b) (w c)) (B3.delta y b c)))))
            (B3.delta m a y))) =
      fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpSum hp3_0 (fun c =>
        fpMul (fpMul (fpMul (u a) (v b)) (w c))
              (fpSum hp3_0 (fun y => fpMul (B3.delta m a y) (B3.delta y b c)))))) := by
    apply fpSum_congr; intro a
    have h2 : ∀ y, fpMul (fpMul (u a) (fpSum hp3_0 (fun b => fpSum hp3_0 (fun c => fpMul (fpMul (v b) (w c)) (B3.delta y b c))))) (B3.delta m a y) =
        fpSum hp3_0 (fun b => fpSum hp3_0 (fun c => fpMul (fpMul (fpMul (u a) (v b)) (w c)) (fpMul (B3.delta m a y) (B3.delta y b c)))) := by
      intro y
      rw [← fpSum_mul_left, ← fpSum_mul_right]
      apply fpSum_congr; intro b
      rw [← fpSum_mul_left, ← fpSum_mul_right]
      apply fpSum_congr; intro c
      calc fpMul (fpMul (u a) (fpMul (fpMul (v b) (w c)) (B3.delta y b c))) (B3.delta m a y)
          = fpMul (fpMul (u a) (fpMul (v b) (w c))) (fpMul (B3.delta y b c) (B3.delta m a y)) := by
              rw [← fpMul_assoc (u a), fpMul_assoc (fpMul (u a) (fpMul (v b) (w c)))]
        _ = fpMul (fpMul (fpMul (u a) (v b)) (w c)) (fpMul (B3.delta m a y) (B3.delta y b c)) := by
              rw [← fpMul_assoc (u a) (v b) (w c), fpMul_comm (B3.delta y b c) (B3.delta m a y)]
    rw [fpSum_congr hp3_0 h2, fpSum_swap hp3_0]
    apply fpSum_congr; intro b
    rw [fpSum_swap hp3_0]
    apply fpSum_congr; intro c
    rw [fpSum_mul_left]
  rw [hL, hR]
  apply fpSum_congr; intro a
  apply fpSum_congr; intro b
  apply fpSum_congr; intro c
  rw [hB3.2.2.1 m a b c]

/-! ### Exact Basis Multiplication in `B(3)` -/

private theorem eB_mul_simple (i1 j1 k1 i2 j2 k2 : Fin 9) (hzero : i1.val = 0 ∨ j2.val = 0)
    (m : Fin B3.dim) :
    vMul (eB i1 j1 k1) (eB i2 j2 k2) m =
    if (monI m).val = i1.val + i2.val ∧ (monJ h9_0 m).val = j1.val + j2.val ∧ (monK h9_0 m).val = k1.val + k2.val
    then fpOfNat hp3_0 (natBinom (i1.val + i2.val) i1.val * natBinom (j1.val + j2.val) j1.val * natBinom (k1.val + k2.val) k1.val)
    else fpZero hp3_0 := by
  unfold eB
  rw [vMul_eIdx]
  unfold B3 BStar heisenbergCoalg heisDeltaCoeff
  dsimp only
  rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]
  by_cases hmatch : (monI m).val = i1.val + i2.val ∧ (monJ h9_0 m).val = j1.val + j2.val ∧ (monK h9_0 m).val = k1.val + k2.val
  · rw [if_pos hmatch, if_pos (by omega)]
    have hk3 : (monK h9_0 m).val - k1.val - k2.val = 0 := by omega
    rw [if_pos (by omega)]
    rw [hk3, hmatch.1, hmatch.2.1, hmatch.2.2, Nat.sub_zero, Nat.add_sub_cancel_left, natBinom_self, Nat.mul_one]
  · rw [if_neg hmatch]
    by_cases hlc : k1.val + k2.val ≤ (monK h9_0 m).val
    · rw [if_pos hlc]
      have hneg : ¬ ((monK h9_0 m).val - k1.val - k2.val ≤ i1.val ∧
          (monK h9_0 m).val - k1.val - k2.val ≤ j2.val ∧
          i1.val - ((monK h9_0 m).val - k1.val - k2.val) + i2.val = (monI m).val ∧
          j1.val + (j2.val - ((monK h9_0 m).val - k1.val - k2.val)) = (monJ h9_0 m).val) := by
        intro hc; apply hmatch; omega
      rw [if_neg hneg]
    · rw [if_neg hlc]

private theorem eB_mul_simple_eq (i1 j1 k1 i2 j2 k2 : Fin 9) (hzero : i1.val = 0 ∨ j2.val = 0)
    (hi : i1.val + i2.val < 9) (hj : j1.val + j2.val < 9) (hk : k1.val + k2.val < 9) :
    vMul (eB i1 j1 k1) (eB i2 j2 k2) =
    vSmul (fpOfNat hp3_0 (natBinom (i1.val + i2.val) i1.val * natBinom (j1.val + j2.val) j1.val * natBinom (k1.val + k2.val) k1.val))
          (eB ⟨i1.val + i2.val, hi⟩ ⟨j1.val + j2.val, hj⟩ ⟨k1.val + k2.val, hk⟩) := by
  funext m
  rw [eB_mul_simple i1 j1 k1 i2 j2 k2 hzero m]
  unfold vSmul eB eIdx
  have hiff : ((monI m).val = i1.val + i2.val ∧ (monJ h9_0 m).val = j1.val + j2.val ∧ (monK h9_0 m).val = k1.val + k2.val) ↔
      m = idx9 ⟨i1.val + i2.val, hi⟩ ⟨j1.val + j2.val, hj⟩ ⟨k1.val + k2.val, hk⟩ := by
    constructor
    · intro ⟨h1, h2, h3⟩; unfold idx9; rw [← monIdx_eta h9_0 m]; congr 1 <;> apply Fin.ext <;> assumption
    · intro h; rw [h, monI_idx9, monJ_idx9, monK_idx9]; exact ⟨rfl, rfl, rfl⟩
  by_cases h : m = idx9 ⟨i1.val + i2.val, hi⟩ ⟨j1.val + j2.val, hj⟩ ⟨k1.val + k2.val, hk⟩
  · rw [if_pos (hiff.mpr h), if_pos h, fpMul_one]
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h, fpMul_zero]

private theorem eB_mul_simple_zero (i1 j1 k1 i2 j2 k2 : Fin 9) (hzero : i1.val = 0 ∨ j2.val = 0)
    (hov : 9 ≤ i1.val + i2.val ∨ 9 ≤ j1.val + j2.val ∨ 9 ≤ k1.val + k2.val) :
    vMul (eB i1 j1 k1) (eB i2 j2 k2) = vZero := by
  funext m
  rw [eB_mul_simple i1 j1 k1 i2 j2 k2 hzero m]
  have h1 := (monI m).isLt; have h2 := (monJ h9_0 m).isLt; have h3 := (monK h9_0 m).isLt
  rw [if_neg (by omega)]; rfl

/-! ### Generators and the 4 Non-Simple Products in `B(3)` -/

private def gX0 : Vec729 := eB ⟨1, by decide⟩ ⟨0, h9_0⟩ ⟨0, h9_0⟩
private def gY0 : Vec729 := eB ⟨0, h9_0⟩ ⟨1, by decide⟩ ⟨0, h9_0⟩
private def gX1 : Vec729 := eB ⟨3, by decide⟩ ⟨0, h9_0⟩ ⟨0, h9_0⟩
private def gY1 : Vec729 := eB ⟨0, h9_0⟩ ⟨3, by decide⟩ ⟨0, h9_0⟩
private def gZ0 : Vec729 := eB ⟨0, h9_0⟩ ⟨0, h9_0⟩ ⟨1, by decide⟩
private def gZ1 : Vec729 := eB ⟨0, h9_0⟩ ⟨0, h9_0⟩ ⟨3, by decide⟩

private theorem monIdx_eq_iff9 (m : Fin B3.dim) (i j k : Fin 9) :
    m = idx9 i j k ↔ (monI m).val = i.val ∧ (monJ h9_0 m).val = j.val ∧ (monK h9_0 m).val = k.val := by
  constructor
  · intro h; rw [h, monI_idx9, monJ_idx9, monK_idx9]; exact ⟨rfl, rfl, rfl⟩
  · intro ⟨h1, h2, h3⟩; unfold idx9; rw [← monIdx_eta h9_0 m]; congr 1 <;> apply Fin.ext <;> assumption

private theorem vMul_gX0_gY0 :
    vMul gX0 gY0 = vAdd (eB ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, h9_0⟩) gZ0 := by
  funext m; unfold gX0 gY0 gZ0 eB vAdd
  rw [vMul_eIdx]; unfold eIdx
  by_cases h1 : m = idx9 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, h9_0⟩
  · subst h1; unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
    rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]; decide
  · by_cases h2 : m = idx9 ⟨0, h9_0⟩ ⟨0, h9_0⟩ ⟨1, by decide⟩
    · subst h2; unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
      rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]; decide
    · rw [if_neg h1, if_neg h2, fpAdd_zero]
      have h1' := fun hc => h1 ((monIdx_eq_iff9 m ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, h9_0⟩).mpr hc)
      have h2' := fun hc => h2 ((monIdx_eq_iff9 m ⟨0, h9_0⟩ ⟨0, h9_0⟩ ⟨1, by decide⟩).mpr hc)
      unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
      rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]
      split
      · split
        · rename_i _ hc; exfalso; dsimp only at h1' h2' hc
          by_cases hk : (monK h9_0 m).val = 0
          · exact h1' ⟨by omega, by omega, hk⟩
          · exact h2' ⟨by omega, by omega, by omega⟩
        · rfl
      · rfl

private theorem vMul_gX0_gY1 :
    vMul gX0 gY1 = vAdd (eB ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨0, h9_0⟩) (eB ⟨0, h9_0⟩ ⟨2, by decide⟩ ⟨1, by decide⟩) := by
  funext m; unfold gX0 gY1 eB vAdd
  rw [vMul_eIdx]; unfold eIdx
  by_cases h1 : m = idx9 ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨0, h9_0⟩
  · subst h1; unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
    rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]; decide
  · by_cases h2 : m = idx9 ⟨0, h9_0⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
    · subst h2; unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
      rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]; decide
    · rw [if_neg h1, if_neg h2, fpAdd_zero]
      have h1' := fun hc => h1 ((monIdx_eq_iff9 m ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨0, h9_0⟩).mpr hc)
      have h2' := fun hc => h2 ((monIdx_eq_iff9 m ⟨0, h9_0⟩ ⟨2, by decide⟩ ⟨1, by decide⟩).mpr hc)
      unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
      rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]
      split
      · split
        · rename_i _ hc; exfalso; dsimp only at h1' h2' hc
          by_cases hk : (monK h9_0 m).val = 0
          · exact h1' ⟨by omega, by omega, hk⟩
          · exact h2' ⟨by omega, by omega, by omega⟩
        · rfl
      · rfl

private theorem vMul_gX1_gY0 :
    vMul gX1 gY0 = vAdd (eB ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨0, h9_0⟩) (eB ⟨2, by decide⟩ ⟨0, h9_0⟩ ⟨1, by decide⟩) := by
  funext m; unfold gX1 gY0 eB vAdd
  rw [vMul_eIdx]; unfold eIdx
  by_cases h1 : m = idx9 ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨0, h9_0⟩
  · subst h1; unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
    rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]; decide
  · by_cases h2 : m = idx9 ⟨2, by decide⟩ ⟨0, h9_0⟩ ⟨1, by decide⟩
    · subst h2; unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
      rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]; decide
    · rw [if_neg h1, if_neg h2, fpAdd_zero]
      have h1' := fun hc => h1 ((monIdx_eq_iff9 m ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨0, h9_0⟩).mpr hc)
      have h2' := fun hc => h2 ((monIdx_eq_iff9 m ⟨2, by decide⟩ ⟨0, h9_0⟩ ⟨1, by decide⟩).mpr hc)
      unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
      rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]
      split
      · split
        · rename_i _ hc; exfalso; dsimp only at h1' h2' hc
          by_cases hk : (monK h9_0 m).val = 0
          · exact h1' ⟨by omega, by omega, hk⟩
          · exact h2' ⟨by omega, by omega, by omega⟩
        · rfl
      · rfl

private theorem vMul_gX1_gY1 :
    vMul gX1 gY1 =
    vAdd (vAdd (eB ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨0, h9_0⟩) (eB ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩))
         (vAdd (eB ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) gZ1) := by
  funext m; unfold gX1 gY1 gZ1 eB vAdd
  rw [vMul_eIdx]; unfold eIdx
  by_cases h0 : m = idx9 ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨0, h9_0⟩
  · subst h0; unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
    rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]; decide
  · by_cases h1 : m = idx9 ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
    · subst h1; unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
      rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]; decide
    · by_cases h2 : m = idx9 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      · subst h2; unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
        rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]; decide
      · by_cases h3 : m = idx9 ⟨0, h9_0⟩ ⟨0, h9_0⟩ ⟨3, by decide⟩
        · subst h3; unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
          rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]; decide
        · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, fpAdd_zero, fpAdd_zero]
          have h0' := fun hc => h0 ((monIdx_eq_iff9 m ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨0, h9_0⟩).mpr hc)
          have h1' := fun hc => h1 ((monIdx_eq_iff9 m ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩).mpr hc)
          have h2' := fun hc => h2 ((monIdx_eq_iff9 m ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩).mpr hc)
          have h3' := fun hc => h3 ((monIdx_eq_iff9 m ⟨0, h9_0⟩ ⟨0, h9_0⟩ ⟨3, by decide⟩).mpr hc)
          unfold B3 BStar heisenbergCoalg heisDeltaCoeff; dsimp only
          rw [monI_idx9, monJ_idx9, monK_idx9, monI_idx9, monJ_idx9, monK_idx9]
          split
          · split
            · rename_i _ hc; exfalso; dsimp only at h0' h1' h2' h3' hc
              by_cases hk0 : (monK h9_0 m).val = 0
              · exact h0' ⟨by omega, by omega, hk0⟩
              · by_cases hk1 : (monK h9_0 m).val = 1
                · exact h1' ⟨by omega, by omega, hk1⟩
                · by_cases hk2 : (monK h9_0 m).val = 2
                  · exact h2' ⟨by omega, by omega, hk2⟩
                  · exact h3' ⟨by omega, by omega, by omega⟩
            · rfl
          · rfl

private theorem vSmul_one (u : Vec729) : vSmul (fpOne hp3_1) u = u := by
  funext m; exact fpOne_mul hp3_1 (u m)

private theorem vSmul_zero (u : Vec729) : vSmul (fpZero hp3_0) u = vZero := by
  funext m; exact fpZero_mul hp3_0 (u m)

private theorem vSmul_smul (c1 c2 : Fin 3) (u : Vec729) :
    vSmul c1 (vSmul c2 u) = vSmul (fpMul c1 c2) u := by
  funext m; exact (fpMul_assoc c1 c2 (u m)).symm

private theorem vAdd_sub_cancel_left (u v : Vec729) : vSub (vAdd u v) u = v := by
  have h : ∀ a b : Fin 3, fpSub (fpAdd a b) a = b := by decide
  funext m; exact h (u m) (v m)

private theorem vSub_self (u : Vec729) : vSub u u = vZero := by
  funext m; exact fpSub_self hp3_0 (u m)

private theorem vComm_gX0_gY0 : vComm gX0 gY0 = gZ0 := by
  unfold vComm
  rw [vMul_gX0_gY0]
  have hYX : vMul gY0 gX0 = eB ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, h9_0⟩ := by
    unfold gY0 gX0
    rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
    exact vSmul_one _
  rw [hYX, vAdd_sub_cancel_left]

private theorem vMul_gX0_sq : vMul gX0 gX0 = vSmul ⟨2, by decide⟩ (eB ⟨2, by decide⟩ ⟨0, h9_0⟩ ⟨0, h9_0⟩) := by
  unfold gX0
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by decide) (by decide) (by decide)]; rfl

private theorem vMul_gY0_sq : vMul gY0 gY0 = vSmul ⟨2, by decide⟩ (eB ⟨0, h9_0⟩ ⟨2, by decide⟩ ⟨0, h9_0⟩) := by
  unfold gY0
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]; rfl

private theorem vMul_gZ0_sq : vMul gZ0 gZ0 = vSmul ⟨2, by decide⟩ (eB ⟨0, h9_0⟩ ⟨0, h9_0⟩ ⟨2, by decide⟩) := by
  unfold gZ0
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]; rfl

private theorem vMul_gX1_sq : vMul gX1 gX1 = vSmul ⟨2, by decide⟩ (eB ⟨6, by decide⟩ ⟨0, h9_0⟩ ⟨0, h9_0⟩) := by
  unfold gX1
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by decide) (by decide) (by decide)]; rfl

private theorem vMul_gY1_sq : vMul gY1 gY1 = vSmul ⟨2, by decide⟩ (eB ⟨0, h9_0⟩ ⟨6, by decide⟩ ⟨0, h9_0⟩) := by
  unfold gY1
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]; rfl

private theorem vMul_gZ1_sq : vMul gZ1 gZ1 = vSmul ⟨2, by decide⟩ (eB ⟨0, h9_0⟩ ⟨0, h9_0⟩ ⟨6, by decide⟩) := by
  unfold gZ1
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]; rfl

private theorem vZ1_formula :
    vAdd (vSub (vComm gX1 gY1) (vMul (vMul (vMul gY0 gY0) (vMul gX0 gX0)) gZ0))
         (vMul (vMul gY0 gX0) (vMul gZ0 gZ0)) = gZ1 := by
  have hY1X1 : vMul gY1 gX1 = eB ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨0, h9_0⟩ := by
    unfold gY1 gX1
    rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
    exact vSmul_one _
  have hT1 : vMul (vMul (vMul gY0 gY0) (vMul gX0 gX0)) gZ0 = eB ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ := by
    rw [vMul_gY0_sq, vMul_gX0_sq, vMul_smul_left, vMul_smul_right, vSmul_smul]
    have h22 : fpMul (⟨2, by decide⟩ : Fin 3) ⟨2, by decide⟩ = fpOne hp3_1 := by decide
    rw [h22, vSmul_one, eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
    change vMul (vSmul (fpOne hp3_1) _) gZ0 = _
    rw [vSmul_one]
    unfold gZ0
    rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by decide) (by decide) (by decide)]
    exact vSmul_one _
  have hT2 : vMul (vMul gY0 gX0) (vMul gZ0 gZ0) = vSmul ⟨2, by decide⟩ (eB ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := by
    have hYX : vMul gY0 gX0 = eB ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, h9_0⟩ := by
      unfold gY0 gX0
      rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
      exact vSmul_one _
    rw [hYX, vMul_gZ0_sq, vMul_smul_right, eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by decide) (by decide) (by decide)]
    change vSmul ⟨2, by decide⟩ (vSmul (fpOne hp3_1) _) = _
    rw [vSmul_one]; rfl
  unfold vComm
  rw [vMul_gX1_gY1, hY1X1, hT1, hT2]
  funext m; unfold vAdd vSub vSmul; dsimp only
  generalize eB ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨0, h9_0⟩ m = a
  generalize eB ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ m = b
  generalize eB ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ m = c
  generalize gZ1 m = d
  revert a b c d; decide

/-! ### The 13 Defining Relations Hold in `B(3)` -/

private theorem vRel_0 : vMul (vMul gX0 gX0) gX0 = vZero := by
  rw [vMul_gX0_sq, vMul_smul_left]; unfold gX0
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by decide) (by decide) (by decide), vSmul_smul]
  have h0 : fpMul (⟨2, by decide⟩ : Fin 3) (fpOfNat hp3_0 (natBinom (2 + 1) 2 * natBinom (0 + 0) 0 * natBinom (0 + 0) 0)) = fpZero hp3_0 := by decide
  rw [h0, vSmul_zero]

private theorem vRel_1 : vMul (vMul gY0 gY0) gY0 = vZero := by
  rw [vMul_gY0_sq, vMul_smul_left]; unfold gY0
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide), vSmul_smul]
  have h0 : fpMul (⟨2, by decide⟩ : Fin 3) (fpOfNat hp3_0 (natBinom (0 + 0) 0 * natBinom (2 + 1) 2 * natBinom (0 + 0) 0)) = fpZero hp3_0 := by decide
  rw [h0, vSmul_zero]

private theorem vRel_2 : vMul (vMul gX1 gX1) gX1 = vZero := by
  rw [vMul_gX1_sq, vMul_smul_left]; unfold gX1
  rw [eB_mul_simple_zero _ _ _ _ _ _ (Or.inr rfl) (Or.inl (by decide))]
  funext m; exact fpMul_zero hp3_0 _

private theorem vRel_3 : vMul (vMul gY1 gY1) gY1 = vZero := by
  rw [vMul_gY1_sq, vMul_smul_left]; unfold gY1
  rw [eB_mul_simple_zero _ _ _ _ _ _ (Or.inl rfl) (Or.inr (Or.inl (by decide)))]
  funext m; exact fpMul_zero hp3_0 _

private theorem vRel_4 : vMul (vMul gZ1 gZ1) gZ1 = vZero := by
  rw [vMul_gZ1_sq, vMul_smul_left]; unfold gZ1
  rw [eB_mul_simple_zero _ _ _ _ _ _ (Or.inl rfl) (Or.inr (Or.inr (by decide)))]
  funext m; exact fpMul_zero hp3_0 _

private theorem vRel_5 : vComm gX0 gX1 = vZero := by
  unfold vComm gX0 gX1
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by decide) (by decide) (by decide),
      eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by decide) (by decide) (by decide)]
  exact vSub_self _

private theorem vRel_6 : vComm gY0 gY1 = vZero := by
  unfold vComm gY0 gY1
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide),
      eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
  exact vSub_self _

private theorem vRel_7 : vSub (vComm gX0 gY1) (vSmul ⟨2, by decide⟩ (vMul (vMul gY0 gY0) gZ0)) = vZero := by
  unfold vComm
  have hY1X0 : vMul gY1 gX0 = eB ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨0, h9_0⟩ := by
    unfold gY1 gX0
    rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
    exact vSmul_one _
  rw [vMul_gX0_gY1, hY1X0, vAdd_sub_cancel_left, vMul_gY0_sq, vMul_smul_left, vSmul_smul]
  have h22 : fpMul (⟨2, by decide⟩ : Fin 3) ⟨2, by decide⟩ = fpOne hp3_1 := by decide
  rw [h22, vSmul_one]; unfold gZ0
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
  change vSub _ (vSmul (fpOne hp3_1) _) = _
  rw [vSmul_one]; exact vSub_self _

private theorem vRel_8 : vSub (vComm gX1 gY0) (vSmul ⟨2, by decide⟩ (vMul (vMul gX0 gX0) gZ0)) = vZero := by
  unfold vComm
  have hY0X1 : vMul gY0 gX1 = eB ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨0, h9_0⟩ := by
    unfold gY0 gX1
    rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
    exact vSmul_one _
  rw [vMul_gX1_gY0, hY0X1, vAdd_sub_cancel_left, vMul_gX0_sq, vMul_smul_left, vSmul_smul]
  have h22 : fpMul (⟨2, by decide⟩ : Fin 3) ⟨2, by decide⟩ = fpOne hp3_1 := by decide
  rw [h22, vSmul_one]; unfold gZ0
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by decide) (by decide) (by decide)]
  change vSub _ (vSmul (fpOne hp3_1) _) = _
  rw [vSmul_one]; exact vSub_self _

private theorem vRel_9 : vComm gX0 gZ0 = vZero := by
  unfold vComm gX0 gZ0
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by decide) (by decide) (by decide),
      eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
  exact vSub_self _

private theorem vRel_10 : vComm gY0 gZ0 = vZero := by
  unfold vComm gY0 gZ0
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide),
      eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
  exact vSub_self _

private theorem vRel_11 : vComm gX1 gZ1 = vZero := by
  unfold vComm gX1 gZ1
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by decide) (by decide) (by decide),
      eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
  exact vSub_self _

private theorem vRel_12 : vComm gY1 gZ1 = vZero := by
  unfold vComm gY1 gZ1
  rw [eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide),
      eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by decide)]
  exact vSub_self _

/-! ### PBW First-Coordinate Identity in `B(3)` -/

private def vPow3 (u : Vec729) : Fin 3 → Vec729
  | ⟨0, _⟩ => vUnit
  | ⟨1, _⟩ => u
  | ⟨2, _⟩ => vMul u u

private def fact3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => fpOne hp3_1
  | ⟨1, _⟩ => fpOne hp3_1
  | ⟨2, _⟩ => ⟨2, by decide⟩

private theorem fact3_sq : ∀ k : Fin 3, fpMul (fact3 k) (fact3 k) = fpOne hp3_1 := by decide

private def pbwCoeff (j0 j1 i0 i1 k0 k1 : Fin 3) : Fin 3 :=
  fpMul (fpMul (fpMul (fact3 j0) (fact3 j1)) (fpMul (fact3 i0) (fact3 i1)))
        (fpMul (fact3 k0) (fact3 k1))

private theorem pbwCoeff_sq (j0 j1 i0 i1 k0 k1 : Fin 3) :
    fpMul (pbwCoeff j0 j1 i0 i1 k0 k1) (pbwCoeff j0 j1 i0 i1 k0 k1) = fpOne hp3_1 := by
  unfold pbwCoeff
  have hsq : ∀ a b : Fin 3, fpMul a a = fpOne hp3_1 → fpMul b b = fpOne hp3_1 →
      fpMul (fpMul a b) (fpMul a b) = fpOne hp3_1 := by
    intro a b ha hb
    calc fpMul (fpMul a b) (fpMul a b)
        = fpMul (fpMul a a) (fpMul b b) := by
            rw [fpMul_assoc, ← fpMul_assoc b, fpMul_comm b a, fpMul_assoc a, ← fpMul_assoc]
      _ = fpOne hp3_1 := by rw [ha, hb, fpMul_one]
  exact hsq _ _ (hsq _ _ (hsq _ _ (fact3_sq j0) (fact3_sq j1)) (hsq _ _ (fact3_sq i0) (fact3_sq i1)))
                (hsq _ _ (fact3_sq k0) (fact3_sq k1))

private theorem vPow3_gY0 (j0 : Fin 3) :
    vPow3 gY0 j0 = vSmul (fact3 j0) (eB ⟨0, h9_0⟩ ⟨j0.val, by omega⟩ ⟨0, h9_0⟩) := by
  match j0 with
  | ⟨0, _⟩ => exact (vSmul_one _).symm
  | ⟨1, _⟩ => exact (vSmul_one _).symm
  | ⟨2, _⟩ => exact vMul_gY0_sq

private theorem vPow3_gY1 (j1 : Fin 3) :
    vPow3 gY1 j1 = vSmul (fact3 j1) (eB ⟨0, h9_0⟩ ⟨3 * j1.val, by omega⟩ ⟨0, h9_0⟩) := by
  match j1 with
  | ⟨0, _⟩ => exact (vSmul_one _).symm
  | ⟨1, _⟩ => exact (vSmul_one _).symm
  | ⟨2, _⟩ => exact vMul_gY1_sq

private theorem vPow3_gX0 (i0 : Fin 3) :
    vPow3 gX0 i0 = vSmul (fact3 i0) (eB ⟨i0.val, by omega⟩ ⟨0, h9_0⟩ ⟨0, h9_0⟩) := by
  match i0 with
  | ⟨0, _⟩ => exact (vSmul_one _).symm
  | ⟨1, _⟩ => exact (vSmul_one _).symm
  | ⟨2, _⟩ => exact vMul_gX0_sq

private theorem vPow3_gX1 (i1 : Fin 3) :
    vPow3 gX1 i1 = vSmul (fact3 i1) (eB ⟨3 * i1.val, by omega⟩ ⟨0, h9_0⟩ ⟨0, h9_0⟩) := by
  match i1 with
  | ⟨0, _⟩ => exact (vSmul_one _).symm
  | ⟨1, _⟩ => exact (vSmul_one _).symm
  | ⟨2, _⟩ => exact vMul_gX1_sq

private theorem vPow3_gZ0 (k0 : Fin 3) :
    vPow3 gZ0 k0 = vSmul (fact3 k0) (eB ⟨0, h9_0⟩ ⟨0, h9_0⟩ ⟨k0.val, by omega⟩) := by
  match k0 with
  | ⟨0, _⟩ => exact (vSmul_one _).symm
  | ⟨1, _⟩ => exact (vSmul_one _).symm
  | ⟨2, _⟩ => exact vMul_gZ0_sq

private theorem vPow3_gZ1 (k1 : Fin 3) :
    vPow3 gZ1 k1 = vSmul (fact3 k1) (eB ⟨0, h9_0⟩ ⟨0, h9_0⟩ ⟨3 * k1.val, by omega⟩) := by
  match k1 with
  | ⟨0, _⟩ => exact (vSmul_one _).symm
  | ⟨1, _⟩ => exact (vSmul_one _).symm
  | ⟨2, _⟩ => exact vMul_gZ1_sq

private theorem binom_3_mod3 : ∀ a b : Fin 3,
    fpOfNat hp3_0 (natBinom (b.val + 3 * a.val) b.val) = fpOne hp3_1 := by decide

private theorem vPBW_eq (j0 j1 i0 i1 k0 k1 : Fin 3) :
    vMul (vMul (vMul (vPow3 gY0 j0) (vPow3 gY1 j1)) (vMul (vPow3 gX0 i0) (vPow3 gX1 i1)))
         (vMul (vPow3 gZ0 k0) (vPow3 gZ1 k1)) =
    vSmul (pbwCoeff j0 j1 i0 i1 k0 k1)
          (eB ⟨i0.val + 3 * i1.val, by omega⟩ ⟨j0.val + 3 * j1.val, by omega⟩ ⟨k0.val + 3 * k1.val, by omega⟩) := by
  have hY : vMul (vPow3 gY0 j0) (vPow3 gY1 j1) =
      vSmul (fpMul (fact3 j0) (fact3 j1)) (eB ⟨0, h9_0⟩ ⟨j0.val + 3 * j1.val, by omega⟩ ⟨0, h9_0⟩) := by
    rw [vPow3_gY0, vPow3_gY1, vMul_smul_left, vMul_smul_right, vSmul_smul,
        eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by dsimp only; omega) (by decide), vSmul_smul]
    simp only [Nat.add_zero, natBinom, Nat.one_mul, Nat.mul_one, binom_3_mod3, fpMul_one]
  have hX : vMul (vPow3 gX0 i0) (vPow3 gX1 i1) =
      vSmul (fpMul (fact3 i0) (fact3 i1)) (eB ⟨i0.val + 3 * i1.val, by omega⟩ ⟨0, h9_0⟩ ⟨0, h9_0⟩) := by
    rw [vPow3_gX0, vPow3_gX1, vMul_smul_left, vMul_smul_right, vSmul_smul,
        eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by dsimp only; omega) (by decide) (by decide), vSmul_smul]
    simp only [Nat.add_zero, natBinom, Nat.mul_one, binom_3_mod3, fpMul_one]
  have hZ : vMul (vPow3 gZ0 k0) (vPow3 gZ1 k1) =
      vSmul (fpMul (fact3 k0) (fact3 k1)) (eB ⟨0, h9_0⟩ ⟨0, h9_0⟩ ⟨k0.val + 3 * k1.val, by omega⟩) := by
    rw [vPow3_gZ0, vPow3_gZ1, vMul_smul_left, vMul_smul_right, vSmul_smul,
        eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by decide) (by decide) (by dsimp only; omega), vSmul_smul]
    simp only [Nat.add_zero, natBinom, Nat.one_mul, binom_3_mod3, fpMul_one]
  rw [hY, hX, hZ, vMul_smul_left, vMul_smul_right (fpMul (fact3 i0) (fact3 i1)), vSmul_smul,
      eB_mul_simple_eq _ _ _ _ _ _ (Or.inl rfl) (by dsimp only; omega) (by dsimp only; omega) (by decide), vSmul_smul]
  simp only [Nat.zero_add, Nat.add_zero, natBinom, natBinom_self, Nat.mul_one, fpOfNat_one hp3_1, fpMul_one]
  rw [vMul_smul_left, vMul_smul_right, vSmul_smul,
      eB_mul_simple_eq _ _ _ _ _ _ (Or.inr rfl) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega), vSmul_smul]
  dsimp only
  simp only [Nat.zero_add, Nat.add_zero, natBinom, natBinom_self, Nat.mul_one, fpOfNat_one hp3_1, fpMul_one]
  unfold pbwCoeff
  congr 1

/-! ### Central Extension `E3 = Vec729 × Fin 3` -/

private abbrev E3 := Vec729 × Fin 3

private def eZero : E3 := (vZero, fpZero hp3_0)
private def eOne : E3 := (vUnit, fpZero hp3_0)
private def eAdd (x y : E3) : E3 := (vAdd x.1 y.1, fpAdd x.2 y.2)
private def eSub (x y : E3) : E3 := (vSub x.1 y.1, fpSub x.2 y.2)
private def eSmul (c : Fin 3) (x : E3) : E3 := (vSmul c x.1, fpMul c x.2)

private def wPair (w : Fin B3.dim → Fin B3.dim → Fin 3) (u v : Vec729) : Fin 3 :=
  fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (u a) (v b)) (w a b)))

private def eMul (w : Fin B3.dim → Fin B3.dim → Fin 3) (x y : E3) : E3 :=
  (vMul x.1 y.1, fpAdd (fpAdd (fpMul x.2 (y.1 B3.unitIdx)) (fpMul (x.1 B3.unitIdx) y.2)) (wPair w x.1 y.1))

private def eComm (w : Fin B3.dim → Fin B3.dim → Fin 3) (x y : E3) : E3 :=
  eSub (eMul w x y) (eMul w y x)

private theorem eAdd_assoc (x y z : E3) : eAdd (eAdd x y) z = eAdd x (eAdd y z) := by
  apply Prod.ext
  · funext m; exact fpAdd_assoc _ _ _
  · exact fpAdd_assoc _ _ _

private theorem eAdd_zero (x : E3) : eAdd x eZero = x := by
  apply Prod.ext
  · funext m; exact fpAdd_zero hp3_0 _
  · exact fpAdd_zero hp3_0 _

private theorem eZero_add (x : E3) : eAdd eZero x = x := by
  apply Prod.ext
  · funext m; exact fpZero_add hp3_0 _
  · exact fpZero_add hp3_0 _

private theorem eSub_self (x : E3) : eSub x x = eZero := by
  apply Prod.ext
  · funext m; exact fpSub_self hp3_0 _
  · exact fpSub_self hp3_0 _

private theorem eSmul_one (x : E3) : eSmul (fpOne hp3_1) x = x := by
  apply Prod.ext
  · funext m; exact fpOne_mul hp3_1 _
  · exact fpOne_mul hp3_1 _

private theorem eSmul_zero (x : E3) : eSmul (fpZero hp3_0) x = eZero := by
  apply Prod.ext
  · funext m; exact fpZero_mul hp3_0 _
  · exact fpZero_mul hp3_0 _

private theorem eSmul_eZero (c : Fin 3) : eSmul c eZero = eZero := by
  apply Prod.ext
  · funext m; exact fpMul_zero hp3_0 _
  · exact fpMul_zero hp3_0 _

private theorem eSmul_add (c : Fin 3) (x y : E3) : eSmul c (eAdd x y) = eAdd (eSmul c x) (eSmul c y) := by
  apply Prod.ext
  · funext m; exact fpMul_add _ _ _
  · exact fpMul_add _ _ _

private theorem eSmul_sub (c : Fin 3) (x y : E3) : eSmul c (eSub x y) = eSub (eSmul c x) (eSmul c y) := by
  apply Prod.ext
  · funext m; exact fpMul_sub hp3_0 _ _ _
  · exact fpMul_sub hp3_0 _ _ _

private theorem eSmul_smul (c1 c2 : Fin 3) (x : E3) : eSmul c1 (eSmul c2 x) = eSmul (fpMul c1 c2) x := by
  apply Prod.ext
  · funext m; exact (fpMul_assoc _ _ _).symm
  · exact (fpMul_assoc _ _ _).symm

private theorem eSub_eq_zero_iff (x y : E3) : eSub x y = eZero ↔ x = y := by
  constructor
  · intro h
    apply Prod.ext
    · funext m; exact (fpSub_eq_zero_iff hp3_0 _ _).mp (congrFun (congrArg Prod.fst h) m)
    · exact (fpSub_eq_zero_iff hp3_0 _ _).mp (congrArg Prod.snd h)
  · intro h; rw [h]; exact eSub_self y

private theorem fpAdd_rearr4 (a1 a2 b1 b2 : Fin 3) :
    fpAdd (fpAdd a1 a2) (fpAdd b1 b2) = fpAdd (fpAdd a1 b1) (fpAdd a2 b2) := by
  rw [fpAdd_assoc a1, ← fpAdd_assoc a2, fpAdd_comm a2 b1, fpAdd_assoc b1, ← fpAdd_assoc a1]

private theorem fpAdd_rearr6 (a1 a2 b1 b2 c1 c2 : Fin 3) :
    fpAdd (fpAdd (fpAdd a1 a2) (fpAdd b1 b2)) (fpAdd c1 c2) =
    fpAdd (fpAdd (fpAdd a1 b1) c1) (fpAdd (fpAdd a2 b2) c2) := by
  rw [fpAdd_rearr4 a1 a2 b1 b2, fpAdd_rearr4 (fpAdd a1 b1) (fpAdd a2 b2) c1 c2]

private theorem eMul_add_left (w : Fin B3.dim → Fin B3.dim → Fin 3) (x1 x2 y : E3) :
    eMul w (eAdd x1 x2) y = eAdd (eMul w x1 y) (eMul w x2 y) := by
  apply Prod.ext
  · exact vMul_add_left x1.1 x2.1 y.1
  · unfold eMul eAdd wPair vAdd; dsimp only
    have hwp : fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (fpAdd (x1.1 a) (x2.1 a)) (y.1 b)) (w a b))) =
        fpAdd (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x1.1 a) (y.1 b)) (w a b))))
              (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x2.1 a) (y.1 b)) (w a b)))) := by
      rw [← fpSum_add]; apply fpSum_congr; intro a; rw [← fpSum_add]; apply fpSum_congr; intro b
      rw [fpAdd_mul, fpAdd_mul]
    rw [hwp, fpAdd_mul, fpAdd_mul]
    generalize fpMul x1.2 (y.1 B3.unitIdx) = a1
    generalize fpMul x2.2 (y.1 B3.unitIdx) = a2
    generalize fpMul (x1.1 B3.unitIdx) y.2 = b1
    generalize fpMul (x2.1 B3.unitIdx) y.2 = b2
    generalize fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x1.1 a) (y.1 b)) (w a b))) = c1
    generalize fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x2.1 a) (y.1 b)) (w a b))) = c2
    exact fpAdd_rearr6 a1 a2 b1 b2 c1 c2

private theorem eMul_add_right (w : Fin B3.dim → Fin B3.dim → Fin 3) (x y1 y2 : E3) :
    eMul w x (eAdd y1 y2) = eAdd (eMul w x y1) (eMul w x y2) := by
  apply Prod.ext
  · exact vMul_add_right x.1 y1.1 y2.1
  · unfold eMul eAdd wPair vAdd; dsimp only
    have hwp : fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x.1 a) (fpAdd (y1.1 b) (y2.1 b))) (w a b))) =
        fpAdd (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x.1 a) (y1.1 b)) (w a b))))
              (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x.1 a) (y2.1 b)) (w a b)))) := by
      rw [← fpSum_add]; apply fpSum_congr; intro a; rw [← fpSum_add]; apply fpSum_congr; intro b
      rw [fpMul_add, fpAdd_mul]
    rw [hwp, fpMul_add, fpMul_add]
    generalize fpMul x.2 (y1.1 B3.unitIdx) = a1
    generalize fpMul x.2 (y2.1 B3.unitIdx) = a2
    generalize fpMul (x.1 B3.unitIdx) y1.2 = b1
    generalize fpMul (x.1 B3.unitIdx) y2.2 = b2
    generalize fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x.1 a) (y1.1 b)) (w a b))) = c1
    generalize fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x.1 a) (y2.1 b)) (w a b))) = c2
    exact fpAdd_rearr6 a1 a2 b1 b2 c1 c2

private theorem eMul_smul_left (w : Fin B3.dim → Fin B3.dim → Fin 3) (c : Fin 3) (x y : E3) :
    eMul w (eSmul c x) y = eSmul c (eMul w x y) := by
  apply Prod.ext
  · exact vMul_smul_left c x.1 y.1
  · unfold eMul eSmul wPair vSmul; dsimp only
    have hwp : fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (fpMul c (x.1 a)) (y.1 b)) (w a b))) =
        fpMul c (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x.1 a) (y.1 b)) (w a b)))) := by
      rw [← fpSum_mul_left]; apply fpSum_congr; intro a; rw [← fpSum_mul_left]; apply fpSum_congr; intro b
      rw [fpMul_assoc c, fpMul_assoc c]
    rw [hwp, fpMul_add, fpMul_add, fpMul_assoc, fpMul_assoc]

private theorem eMul_smul_right (w : Fin B3.dim → Fin B3.dim → Fin 3) (c : Fin 3) (x y : E3) :
    eMul w x (eSmul c y) = eSmul c (eMul w x y) := by
  apply Prod.ext
  · exact vMul_smul_right c x.1 y.1
  · unfold eMul eSmul wPair vSmul; dsimp only
    have hwp : fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x.1 a) (fpMul c (y.1 b))) (w a b))) =
        fpMul c (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x.1 a) (y.1 b)) (w a b)))) := by
      rw [← fpSum_mul_left]; apply fpSum_congr; intro a; rw [← fpSum_mul_left]; apply fpSum_congr; intro b
      rw [← fpMul_assoc (x.1 a), fpMul_comm (x.1 a) c, fpMul_assoc c, fpMul_assoc c]
    rw [hwp, fpMul_add, fpMul_add, ← fpMul_assoc x.2, fpMul_comm x.2 c, fpMul_assoc,
        ← fpMul_assoc (x.1 B3.unitIdx), fpMul_comm (x.1 B3.unitIdx) c, fpMul_assoc]

private theorem eSub_eq_add_two (x y : E3) : eSub x y = eAdd x (eSmul ⟨2, by decide⟩ y) := by
  have h : ∀ a b : Fin 3, fpSub a b = fpAdd a (fpMul ⟨2, by decide⟩ b) := by decide
  apply Prod.ext
  · funext m; exact h _ _
  · exact h _ _

private theorem eMul_sub_left (w : Fin B3.dim → Fin B3.dim → Fin 3) (x1 x2 y : E3) :
    eMul w (eSub x1 x2) y = eSub (eMul w x1 y) (eMul w x2 y) := by
  rw [eSub_eq_add_two, eMul_add_left, eMul_smul_left, ← eSub_eq_add_two]

private theorem eMul_sub_right (w : Fin B3.dim → Fin B3.dim → Fin 3) (x y1 y2 : E3) :
    eMul w x (eSub y1 y2) = eSub (eMul w x y1) (eMul w x y2) := by
  rw [eSub_eq_add_two, eMul_add_right, eMul_smul_right, ← eSub_eq_add_two]

private theorem eMul_zero_left (w : Fin B3.dim → Fin B3.dim → Fin 3) (y : E3) :
    eMul w eZero y = eZero := by
  calc eMul w eZero y = eMul w (eSmul (fpZero hp3_0) eZero) y := by rw [eSmul_zero]
    _ = eSmul (fpZero hp3_0) (eMul w eZero y) := eMul_smul_left w _ eZero y
    _ = eZero := eSmul_zero _

private theorem eMul_zero_right (w : Fin B3.dim → Fin B3.dim → Fin 3) (x : E3) :
    eMul w x eZero = eZero := by
  calc eMul w x eZero = eMul w x (eSmul (fpZero hp3_0) eZero) := by rw [eSmul_zero]
    _ = eSmul (fpZero hp3_0) (eMul w x eZero) := eMul_smul_right w _ x eZero
    _ = eZero := eSmul_zero _

private theorem eMul_one_left (w : Fin B3.dim → Fin B3.dim → Fin 3)
    (haug : InAug2 hp3_0 B3 w) (x : E3) : eMul w eOne x = x := by
  have hEps : HasStdEps hp3_1 B3 := heisenbergCoalg_hasStdEps hp3_1 h9_0
  have hw := (inAug2_std_iff hEps w).mp haug
  apply Prod.ext
  · exact vMul_one_left x.1
  · unfold eMul eOne vUnit eIdx wPair; dsimp only
    rw [if_pos rfl, fpZero_mul, fpZero_add, fpOne_mul hp3_1]
    have hwp : fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (if a = B3.unitIdx then fpOne hp3_1 else fpZero hp3_0) (x.1 b)) (w a b))) = fpZero hp3_0 := by
      rw [fpSum_single hp3_0 B3.unitIdx]
      · apply fpSum_eq_zero; intro b; rw [hw.1 b, fpMul_zero]
      · intro a ha; apply fpSum_eq_zero; intro b; rw [if_neg ha, fpZero_mul, fpZero_mul]
    rw [hwp, fpAdd_zero]

private theorem eMul_one_right (w : Fin B3.dim → Fin B3.dim → Fin 3)
    (haug : InAug2 hp3_0 B3 w) (x : E3) : eMul w x eOne = x := by
  have hEps : HasStdEps hp3_1 B3 := heisenbergCoalg_hasStdEps hp3_1 h9_0
  have hw := (inAug2_std_iff hEps w).mp haug
  apply Prod.ext
  · exact vMul_one_right x.1
  · unfold eMul eOne vUnit eIdx wPair; dsimp only
    rw [if_pos rfl, fpMul_one, fpMul_zero, fpAdd_zero]
    have hwp : fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x.1 a) (if b = B3.unitIdx then fpOne hp3_1 else fpZero hp3_0)) (w a b))) = fpZero hp3_0 := by
      apply fpSum_eq_zero; intro a
      rw [fpSum_single hp3_0 B3.unitIdx]
      · rw [hw.2 a, fpMul_zero]
      · intro b hb; rw [if_neg hb, fpMul_zero, fpZero_mul]
    rw [hwp, fpAdd_zero]

private theorem eMul_assoc (w : Fin B3.dim → Fin B3.dim → Fin 3)
    (hcoc : IsCobar2Cocycle hp3_1 B3 w) (x y z : E3) :
    eMul w (eMul w x y) z = eMul w x (eMul w y z) := by
  have hB3 : IsCoalg hp3_1 B3 := heisenbergCoalg_isCoalg hp3_1 h9_0 (isPPowerLike_sq isOddPrime_3)
  have hEps : HasStdEps hp3_1 B3 := heisenbergCoalg_hasStdEps hp3_1 h9_0
  have hw := (inAug2_std_iff hEps w).mp hcoc.1
  apply Prod.ext
  · exact vMul_assoc x.1 y.1 z.1
  · unfold eMul; dsimp only
    rw [vMul_unit_coord, vMul_unit_coord]
    -- Show wPair w x.1 y.1 * z.1(1) + wPair w (x.1*y.1) z.1 = x.1(1) * wPair w y.1 z.1 + wPair w x.1 (y.1*z.1)
    have hcoc_eq : fpAdd (fpMul (wPair w x.1 y.1) (z.1 B3.unitIdx)) (wPair w (vMul x.1 y.1) z.1) =
        fpAdd (fpMul (x.1 B3.unitIdx) (wPair w y.1 z.1)) (wPair w x.1 (vMul y.1 z.1)) := by
      -- Express both sides as triple sums over a, b, c
      have hL1 : fpMul (wPair w x.1 y.1) (z.1 B3.unitIdx) =
          fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpSum hp3_0 (fun c =>
            fpMul (fpMul (fpMul (x.1 a) (y.1 b)) (z.1 c)) (if c = B3.unitIdx then w a b else fpZero hp3_0)))) := by
        unfold wPair
        rw [← fpSum_mul_right]; apply fpSum_congr; intro a
        rw [← fpSum_mul_right]; apply fpSum_congr; intro b
        rw [fpSum_single hp3_0 B3.unitIdx]
        · rw [if_pos rfl, fpMul_assoc (fpMul (x.1 a) (y.1 b)), fpMul_comm (w a b) (z.1 B3.unitIdx), ← fpMul_assoc]
        · intro c hc; rw [if_neg hc, fpMul_zero]
      have hL2 : wPair w (vMul x.1 y.1) z.1 =
          fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpSum hp3_0 (fun c =>
            fpMul (fpMul (fpMul (x.1 a) (y.1 b)) (z.1 c))
                  (fpSum hp3_0 (fun m => fpMul (w m c) (B3.delta m a b)))))) := by
        unfold wPair vMul
        have h1 : ∀ m, fpSum hp3_0 (fun c =>
            fpMul (fpMul (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x.1 a) (y.1 b)) (B3.delta m a b)))) (z.1 c)) (w m c)) =
            fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpSum hp3_0 (fun c =>
              fpMul (fpMul (fpMul (x.1 a) (y.1 b)) (z.1 c)) (fpMul (w m c) (B3.delta m a b))))) := by
          intro m
          have h1a : ∀ c, fpMul (fpMul (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (x.1 a) (y.1 b)) (B3.delta m a b)))) (z.1 c)) (w m c) =
              fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (fpMul (x.1 a) (y.1 b)) (z.1 c)) (fpMul (w m c) (B3.delta m a b)))) := by
            intro c
            rw [fpMul_assoc, ← fpSum_mul_right]; apply fpSum_congr; intro a
            rw [← fpSum_mul_right]; apply fpSum_congr; intro b
            rw [fpMul_assoc (fpMul (x.1 a) (y.1 b)), fpMul_comm (B3.delta m a b) (fpMul (z.1 c) (w m c)),
                fpMul_assoc (z.1 c), ← fpMul_assoc (fpMul (x.1 a) (y.1 b))]
          rw [fpSum_congr hp3_0 h1a, fpSum_swap hp3_0]; apply fpSum_congr; intro a; rw [fpSum_swap hp3_0]
        rw [fpSum_congr hp3_0 h1, fpSum_swap hp3_0]; apply fpSum_congr; intro a
        rw [fpSum_swap hp3_0]; apply fpSum_congr; intro b
        rw [fpSum_swap hp3_0]; apply fpSum_congr; intro c
        rw [fpSum_mul_left]
      have hR1 : fpMul (x.1 B3.unitIdx) (wPair w y.1 z.1) =
          fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpSum hp3_0 (fun c =>
            fpMul (fpMul (fpMul (x.1 a) (y.1 b)) (z.1 c)) (if a = B3.unitIdx then w b c else fpZero hp3_0)))) := by
        unfold wPair; symm
        rw [fpSum_single hp3_0 B3.unitIdx]
        · rw [← fpSum_mul_left]; apply fpSum_congr; intro b
          rw [← fpSum_mul_left]; apply fpSum_congr; intro c
          rw [if_pos rfl, fpMul_assoc (x.1 B3.unitIdx), fpMul_assoc (x.1 B3.unitIdx)]
        · intro a ha; apply fpSum_eq_zero; intro b; apply fpSum_eq_zero; intro c
          rw [if_neg ha, fpMul_zero]
      have hR2 : wPair w x.1 (vMul y.1 z.1) =
          fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpSum hp3_0 (fun c =>
            fpMul (fpMul (fpMul (x.1 a) (y.1 b)) (z.1 c))
                  (fpSum hp3_0 (fun m => fpMul (w a m) (B3.delta m b c)))))) := by
        unfold wPair vMul
        apply fpSum_congr; intro a
        have h2 : ∀ m, fpMul (fpMul (x.1 a) (fpSum hp3_0 (fun b => fpSum hp3_0 (fun c => fpMul (fpMul (y.1 b) (z.1 c)) (B3.delta m b c))))) (w a m) =
            fpSum hp3_0 (fun b => fpSum hp3_0 (fun c => fpMul (fpMul (fpMul (x.1 a) (y.1 b)) (z.1 c)) (fpMul (w a m) (B3.delta m b c)))) := by
          intro m
          rw [← fpSum_mul_left, ← fpSum_mul_right]; apply fpSum_congr; intro b
          rw [← fpSum_mul_left, ← fpSum_mul_right]; apply fpSum_congr; intro c
          calc fpMul (fpMul (x.1 a) (fpMul (fpMul (y.1 b) (z.1 c)) (B3.delta m b c))) (w a m)
              = fpMul (fpMul (x.1 a) (fpMul (y.1 b) (z.1 c))) (fpMul (B3.delta m b c) (w a m)) := by
                  rw [← fpMul_assoc (x.1 a), fpMul_assoc (fpMul (x.1 a) (fpMul (y.1 b) (z.1 c)))]
            _ = fpMul (fpMul (fpMul (x.1 a) (y.1 b)) (z.1 c)) (fpMul (w a m) (B3.delta m b c)) := by
                  rw [← fpMul_assoc (x.1 a) (y.1 b) (z.1 c), fpMul_comm (B3.delta m b c) (w a m)]
        rw [fpSum_congr hp3_0 h2, fpSum_swap hp3_0]; apply fpSum_congr; intro b
        rw [fpSum_swap hp3_0]; apply fpSum_congr; intro c
        rw [fpSum_mul_left]
      rw [hL1, hL2, hR1, hR2, ← fpSum_add, ← fpSum_add]
      apply fpSum_congr; intro a
      rw [← fpSum_add, ← fpSum_add]; apply fpSum_congr; intro b
      rw [← fpSum_add, ← fpSum_add]; apply fpSum_congr; intro c
      rw [← fpMul_add, ← fpMul_add]
      apply congrArg (fpMul _)
      -- Show (if c=1 then w a b else 0) + ∑_m w m c Δ(m;a,b) = (if a=1 then w b c else 0) + ∑_m w a m Δ(m;b,c)
      have htermL : fpSum hp3_0 (fun m => fpMul (w m c) (B3.delta m a b)) =
          fpAdd (fpSum hp3_0 (fun m => fpMul (w m c) (redDelta hp3_1 B3 m a b)))
                (fpAdd (if b = B3.unitIdx then w a c else fpZero hp3_0)
                       (if a = B3.unitIdx then w b c else fpZero hp3_0)) := by
        by_cases ha : a = B3.unitIdx
        · subst ha
          have hred0 : fpSum hp3_0 (fun m => fpMul (w m c) (redDelta hp3_1 B3 m B3.unitIdx b)) = fpZero hp3_0 := by
            apply fpSum_eq_zero; intro m; rw [redDelta_std hB3 hEps, if_pos (Or.inl rfl), fpMul_zero]
          rw [hred0, fpZero_add, if_pos rfl]
          have hbw : (if b = B3.unitIdx then w B3.unitIdx c else fpZero hp3_0) = fpZero hp3_0 := by
            split; exact hw.1 c; rfl
          rw [hbw, fpZero_add, fpSum_single hp3_0 b]
          · rw [delta_unit_left_std hB3 hEps, if_pos rfl, fpMul_one]
          · intro m hm; rw [delta_unit_left_std hB3 hEps, if_neg hm, fpMul_zero]
        · by_cases hb : b = B3.unitIdx
          · subst hb
            have hred0 : fpSum hp3_0 (fun m => fpMul (w m c) (redDelta hp3_1 B3 m a B3.unitIdx)) = fpZero hp3_0 := by
              apply fpSum_eq_zero; intro m; rw [redDelta_std hB3 hEps, if_pos (Or.inr rfl), fpMul_zero]
            rw [hred0, fpZero_add, if_pos rfl, if_neg ha, fpAdd_zero, fpSum_single hp3_0 a]
            · rw [delta_unit_right_std hB3 hEps, if_pos rfl, fpMul_one]
            · intro m hm; rw [delta_unit_right_std hB3 hEps, if_neg hm, fpMul_zero]
          · rw [if_neg hb, if_neg ha, fpAdd_zero, fpAdd_zero]
            apply fpSum_congr; intro m
            rw [redDelta_std hB3 hEps, if_neg (fun h => h.elim ha hb)]
      have htermR : fpSum hp3_0 (fun m => fpMul (w a m) (B3.delta m b c)) =
          fpAdd (fpSum hp3_0 (fun m => fpMul (w a m) (redDelta hp3_1 B3 m b c)))
                (fpAdd (if c = B3.unitIdx then w a b else fpZero hp3_0)
                       (if b = B3.unitIdx then w a c else fpZero hp3_0)) := by
        by_cases hb : b = B3.unitIdx
        · subst hb
          have hred0 : fpSum hp3_0 (fun m => fpMul (w a m) (redDelta hp3_1 B3 m B3.unitIdx c)) = fpZero hp3_0 := by
            apply fpSum_eq_zero; intro m; rw [redDelta_std hB3 hEps, if_pos (Or.inl rfl), fpMul_zero]
          rw [hred0, fpZero_add, if_pos rfl]
          have hcw : (if c = B3.unitIdx then w a B3.unitIdx else fpZero hp3_0) = fpZero hp3_0 := by
            split; exact hw.2 a; rfl
          rw [hcw, fpZero_add, fpSum_single hp3_0 c]
          · rw [delta_unit_left_std hB3 hEps, if_pos rfl, fpMul_one]
          · intro m hm; rw [delta_unit_left_std hB3 hEps, if_neg hm, fpMul_zero]
        · by_cases hc : c = B3.unitIdx
          · subst hc
            have hred0 : fpSum hp3_0 (fun m => fpMul (w a m) (redDelta hp3_1 B3 m b B3.unitIdx)) = fpZero hp3_0 := by
              apply fpSum_eq_zero; intro m; rw [redDelta_std hB3 hEps, if_pos (Or.inr rfl), fpMul_zero]
            rw [hred0, fpZero_add, if_pos rfl, if_neg hb, fpAdd_zero, fpSum_single hp3_0 b]
            · rw [delta_unit_right_std hB3 hEps, if_pos rfl, fpMul_one]
            · intro m hm; rw [delta_unit_right_std hB3 hEps, if_neg hm, fpMul_zero]
          · rw [if_neg hc, if_neg hb, fpAdd_zero, fpAdd_zero]
            apply fpSum_congr; intro m
            rw [redDelta_std hB3 hEps, if_neg (fun h => h.elim hb hc)]
      have hd2 : fpSum hp3_0 (fun m => fpMul (w m c) (redDelta hp3_1 B3 m a b)) =
          fpSum hp3_0 (fun m => fpMul (w a m) (redDelta hp3_1 B3 m b c)) :=
        (fpSub_eq_zero_iff hp3_0 _ _).mp (hcoc.2 a b c)
      rw [htermL, htermR, hd2]
      generalize (if c = B3.unitIdx then w a b else fpZero hp3_0) = t1
      generalize (if a = B3.unitIdx then w b c else fpZero hp3_0) = t2
      generalize (if b = B3.unitIdx then w a c else fpZero hp3_0) = t3
      generalize fpSum hp3_0 (fun m => fpMul (w a m) (redDelta hp3_1 B3 m b c)) = s
      revert t1 t2 t3 s; decide
    rw [fpAdd_mul, fpAdd_mul, fpMul_add, fpMul_add]
    have hlin : fpAdd (fpMul (fpMul x.2 (y.1 B3.unitIdx)) (z.1 B3.unitIdx))
                      (fpAdd (fpMul (fpMul (x.1 B3.unitIdx) y.2) (z.1 B3.unitIdx))
                             (fpMul (fpMul (x.1 B3.unitIdx) (y.1 B3.unitIdx)) z.2)) =
        fpAdd (fpMul x.2 (fpMul (y.1 B3.unitIdx) (z.1 B3.unitIdx)))
              (fpAdd (fpMul (x.1 B3.unitIdx) (fpMul y.2 (z.1 B3.unitIdx)))
                     (fpMul (x.1 B3.unitIdx) (fpMul (y.1 B3.unitIdx) z.2))) := by
      rw [fpMul_assoc, fpMul_assoc, fpMul_assoc]
    have hstep1 : ∀ a b c d e : Fin 3,
        fpAdd (fpAdd (fpAdd (fpAdd a b) d) c) e = fpAdd (fpAdd a (fpAdd b c)) (fpAdd d e) := by
      intro a b c d e
      rw [fpAdd_assoc (fpAdd a b) d c, fpAdd_comm d c, ← fpAdd_assoc (fpAdd a b) c d,
          fpAdd_assoc (fpAdd (fpAdd a b) c) d e, fpAdd_assoc a b c]
    have hstep3 : ∀ a b c d e : Fin 3,
        fpAdd (fpAdd a (fpAdd b c)) (fpAdd d e) = fpAdd (fpAdd a (fpAdd (fpAdd b c) d)) e := by
      intro a b c d e; rw [← fpAdd_assoc (fpAdd a (fpAdd b c)) d e, fpAdd_assoc a (fpAdd b c) d]
    rw [hstep1, hlin, hcoc_eq, hstep3]

/-! ### Commutator Laws in `E3` -/

private theorem eComm_anticomm (w : Fin B3.dim → Fin B3.dim → Fin 3) (x y : E3) :
    eComm w y x = eSmul ⟨2, by decide⟩ (eComm w x y) := by
  have h : ∀ a b : Fin 3, fpSub b a = fpMul ⟨2, by decide⟩ (fpSub a b) := by decide
  apply Prod.ext
  · funext m; exact h _ _
  · exact h _ _

private theorem eComm_self (w : Fin B3.dim → Fin B3.dim → Fin 3) (x : E3) :
    eComm w x x = eZero := eSub_self _

private theorem eComm_add_right (w : Fin B3.dim → Fin B3.dim → Fin 3) (x y1 y2 : E3) :
    eComm w x (eAdd y1 y2) = eAdd (eComm w x y1) (eComm w x y2) := by
  unfold eComm; rw [eMul_add_right, eMul_add_left]
  have h : ∀ a1 a2 b1 b2 : Fin 3, fpSub (fpAdd a1 a2) (fpAdd b1 b2) = fpAdd (fpSub a1 b1) (fpSub a2 b2) := by decide
  apply Prod.ext
  · funext m; exact h _ _ _ _
  · exact h _ _ _ _

private theorem eComm_sub_right (w : Fin B3.dim → Fin B3.dim → Fin 3) (x y1 y2 : E3) :
    eComm w x (eSub y1 y2) = eSub (eComm w x y1) (eComm w x y2) := by
  unfold eComm; rw [eMul_sub_right, eMul_sub_left]
  have h : ∀ a1 a2 b1 b2 : Fin 3, fpSub (fpSub a1 a2) (fpSub b1 b2) = fpSub (fpSub a1 b1) (fpSub a2 b2) := by decide
  apply Prod.ext
  · funext m; exact h _ _ _ _
  · exact h _ _ _ _

private theorem eComm_smul_right (w : Fin B3.dim → Fin B3.dim → Fin 3) (c : Fin 3) (x y : E3) :
    eComm w x (eSmul c y) = eSmul c (eComm w x y) := by
  unfold eComm; rw [eMul_smul_right, eMul_smul_left, eSmul_sub]

private theorem eComm_zero_left (w : Fin B3.dim → Fin B3.dim → Fin 3) (y : E3) :
    eComm w eZero y = eZero := by
  unfold eComm; rw [eMul_zero_left, eMul_zero_right, eSub_self]

private theorem eComm_zero_right (w : Fin B3.dim → Fin B3.dim → Fin 3) (x : E3) :
    eComm w x eZero = eZero := by
  unfold eComm; rw [eMul_zero_right, eMul_zero_left, eSub_self]

private theorem eComm_eq_zero_iff (w : Fin B3.dim → Fin B3.dim → Fin 3) (x y : E3) :
    eComm w x y = eZero ↔ eMul w x y = eMul w y x := eSub_eq_zero_iff _ _

private theorem eComm_mul_right (w : Fin B3.dim → Fin B3.dim → Fin 3)
    (hcoc : IsCobar2Cocycle hp3_1 B3 w) (a b c : E3) :
    eComm w a (eMul w b c) = eAdd (eMul w (eComm w a b) c) (eMul w b (eComm w a c)) := by
  unfold eComm
  rw [eMul_sub_left, eMul_sub_right, eMul_assoc w hcoc, eMul_assoc w hcoc, eMul_assoc w hcoc]
  have h : ∀ u v t : Fin 3, fpSub u t = fpAdd (fpSub u v) (fpSub v t) := by decide
  apply Prod.ext
  · funext m; exact h _ _ _
  · exact h _ _ _

private theorem eComm_mul_left (w : Fin B3.dim → Fin B3.dim → Fin 3)
    (hcoc : IsCobar2Cocycle hp3_1 B3 w) (a b c : E3) :
    eComm w (eMul w a b) c = eAdd (eMul w (eComm w a c) b) (eMul w a (eComm w b c)) := by
  unfold eComm
  rw [eMul_sub_left, eMul_sub_right, eMul_assoc w hcoc, eMul_assoc w hcoc, eMul_assoc w hcoc]
  have h : ∀ u v t : Fin 3, fpSub u t = fpAdd (fpSub v t) (fpSub u v) := by decide
  apply Prod.ext
  · funext m; exact h _ _ _
  · exact h _ _ _

private theorem eComm_jacobi (w : Fin B3.dim → Fin B3.dim → Fin 3)
    (hcoc : IsCobar2Cocycle hp3_1 B3 w) (a b c : E3) :
    eComm w a (eComm w b c) = eAdd (eComm w (eComm w a b) c) (eComm w b (eComm w a c)) := by
  unfold eComm
  simp only [eMul_sub_left, eMul_sub_right, eMul_assoc w hcoc]
  have h4 : ∀ a b c d : Fin 3, fpSub (fpSub a b) (fpSub c d) = fpAdd (fpSub a c) (fpSub d b) := by decide
  have h4' : ∀ a b c d : Fin 3, fpSub (fpSub a b) (fpSub c d) = fpAdd (fpSub a b) (fpSub d c) := by decide
  have h3 : ∀ u v t : Fin 3, fpSub u t = fpAdd (fpSub u v) (fpSub v t) := by decide
  have h : ∀ x1 x2 x3 x4 x5 x6 : Fin 3,
      fpSub (fpSub x1 x2) (fpSub x3 x4) =
      fpAdd (fpSub (fpSub x1 x5) (fpSub x6 x4)) (fpSub (fpSub x5 x3) (fpSub x2 x6)) := by
    intro x1 x2 x3 x4 x5 x6
    rw [h4 x1 x2 x3 x4, h4' x1 x5 x6 x4, h4' x5 x3 x2 x6, fpAdd_rearr4, ← h3 x1 x5 x3, ← h3 x4 x6 x2]
  apply Prod.ext
  · funext m; exact h _ _ _ _ _ _
  · exact h _ _ _ _ _ _

/-! ### Linearity Framework for the 13 Relation Functionals `Φ : Ω²(B*(3)) → 𝔽₃¹³` -/

private def IsLinearExpr (F : (Fin B3.dim → Fin B3.dim → Fin 3) → E3) : Prop :=
  (∀ w1 w2, (F w1).1 = (F w2).1) ∧
  (∀ w1 w2, (F (fun a b => fpAdd (w1 a b) (w2 a b))).2 = fpAdd (F w1).2 (F w2).2) ∧
  (∀ c w, (F (fun a b => fpMul c (w a b))).2 = fpMul c (F w).2)

private theorem isLinearExpr_const (u : Vec729) : IsLinearExpr (fun _ => (u, fpZero hp3_0)) :=
  ⟨fun _ _ => rfl, fun _ _ => (fpAdd_zero hp3_0 _).symm, fun _ _ => (fpMul_zero hp3_0 _).symm⟩

private theorem isLinearExpr_add {F G : (Fin B3.dim → Fin B3.dim → Fin 3) → E3}
    (hF : IsLinearExpr F) (hG : IsLinearExpr G) : IsLinearExpr (fun w => eAdd (F w) (G w)) := by
  refine ⟨fun w1 w2 => by unfold eAdd; dsimp only; rw [hF.1 w1 w2, hG.1 w1 w2], fun w1 w2 => ?_, fun c w => ?_⟩
  · unfold eAdd; dsimp only; rw [hF.2.1 w1 w2, hG.2.1 w1 w2]
    generalize (F w1).2 = a; generalize (F w2).2 = b; generalize (G w1).2 = c; generalize (G w2).2 = d
    revert a b c d; decide
  · unfold eAdd; dsimp only; rw [hF.2.2 c w, hG.2.2 c w, fpMul_add]

private theorem isLinearExpr_sub {F G : (Fin B3.dim → Fin B3.dim → Fin 3) → E3}
    (hF : IsLinearExpr F) (hG : IsLinearExpr G) : IsLinearExpr (fun w => eSub (F w) (G w)) := by
  refine ⟨fun w1 w2 => by unfold eSub; dsimp only; rw [hF.1 w1 w2, hG.1 w1 w2], fun w1 w2 => ?_, fun c w => ?_⟩
  · unfold eSub; dsimp only; rw [hF.2.1 w1 w2, hG.2.1 w1 w2]
    generalize (F w1).2 = a; generalize (F w2).2 = b; generalize (G w1).2 = c; generalize (G w2).2 = d
    revert a b c d; decide
  · unfold eSub; dsimp only; rw [hF.2.2 c w, hG.2.2 c w, fpMul_sub hp3_0]

private theorem isLinearExpr_smul (k : Fin 3) {F : (Fin B3.dim → Fin B3.dim → Fin 3) → E3}
    (hF : IsLinearExpr F) : IsLinearExpr (fun w => eSmul k (F w)) := by
  refine ⟨fun w1 w2 => by unfold eSmul; dsimp only; rw [hF.1 w1 w2], fun w1 w2 => ?_, fun c w => ?_⟩
  · unfold eSmul; dsimp only; rw [hF.2.1 w1 w2, fpMul_add]
  · unfold eSmul; dsimp only; rw [hF.2.2 c w, ← fpMul_assoc, fpMul_comm k c, fpMul_assoc]

private theorem isLinearExpr_mul {F G : (Fin B3.dim → Fin B3.dim → Fin 3) → E3}
    (hF : IsLinearExpr F) (hG : IsLinearExpr G) : IsLinearExpr (fun w => eMul w (F w) (G w)) := by
  refine ⟨fun w1 w2 => by unfold eMul; dsimp only; rw [hF.1 w1 w2, hG.1 w1 w2], fun w1 w2 => ?_, fun c w => ?_⟩
  · unfold eMul wPair; dsimp only
    rw [hF.2.1 w1 w2, hG.2.1 w1 w2, hF.1 (fun a b => fpAdd (w1 a b) (w2 a b)) w1,
        hG.1 (fun a b => fpAdd (w1 a b) (w2 a b)) w1, hF.1 w2 w1, hG.1 w2 w1]
    have hwp : fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul ((F w1).1 a) ((G w1).1 b)) (fpAdd (w1 a b) (w2 a b)))) =
        fpAdd (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul ((F w1).1 a) ((G w1).1 b)) (w1 a b))))
              (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul ((F w1).1 a) ((G w1).1 b)) (w2 a b)))) := by
      rw [← fpSum_add]; apply fpSum_congr; intro a; rw [← fpSum_add]; apply fpSum_congr; intro b; rw [fpMul_add]
    rw [hwp, fpAdd_mul, fpMul_add]
    generalize fpMul (F w1).2 ((G w1).1 B3.unitIdx) = a1
    generalize fpMul (F w2).2 ((G w1).1 B3.unitIdx) = a2
    generalize fpMul ((F w1).1 B3.unitIdx) (G w1).2 = b1
    generalize fpMul ((F w1).1 B3.unitIdx) (G w2).2 = b2
    generalize fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul ((F w1).1 a) ((G w1).1 b)) (w1 a b))) = c1
    generalize fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul ((F w1).1 a) ((G w1).1 b)) (w2 a b))) = c2
    exact fpAdd_rearr6 a1 a2 b1 b2 c1 c2
  · unfold eMul wPair; dsimp only
    rw [hF.2.2 c w, hG.2.2 c w, hF.1 (fun a b => fpMul c (w a b)) w, hG.1 (fun a b => fpMul c (w a b)) w]
    have hwp : fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul ((F w).1 a) ((G w).1 b)) (fpMul c (w a b)))) =
        fpMul c (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul ((F w).1 a) ((G w).1 b)) (w a b)))) := by
      rw [← fpSum_mul_left]; apply fpSum_congr; intro a; rw [← fpSum_mul_left]; apply fpSum_congr; intro b
      rw [← fpMul_assoc, fpMul_comm _ c, fpMul_assoc]
    rw [hwp, fpMul_add, fpMul_add, fpMul_assoc, ← fpMul_assoc ((F w).1 B3.unitIdx), fpMul_comm ((F w).1 B3.unitIdx) c, fpMul_assoc]

private theorem isLinearExpr_comm {F G : (Fin B3.dim → Fin B3.dim → Fin 3) → E3}
    (hF : IsLinearExpr F) (hG : IsLinearExpr G) : IsLinearExpr (fun w => eComm w (F w) (G w)) :=
  isLinearExpr_sub (isLinearExpr_mul hF hG) (isLinearExpr_mul hG hF)

/-! ### Lifted Generators and the 13 Relation Expressions in `E3` -/

private def tX0 : (Fin B3.dim → Fin B3.dim → Fin 3) → E3 := fun _ => (gX0, fpZero hp3_0)
private def tY0 : (Fin B3.dim → Fin B3.dim → Fin 3) → E3 := fun _ => (gY0, fpZero hp3_0)
private def tX1 : (Fin B3.dim → Fin B3.dim → Fin 3) → E3 := fun _ => (gX1, fpZero hp3_0)
private def tY1 : (Fin B3.dim → Fin B3.dim → Fin 3) → E3 := fun _ => (gY1, fpZero hp3_0)

private def tZ0 (w : Fin B3.dim → Fin B3.dim → Fin 3) : E3 := eComm w (tX0 w) (tY0 w)

private def tZ1 (w : Fin B3.dim → Fin B3.dim → Fin 3) : E3 :=
  eAdd (eSub (eComm w (tX1 w) (tY1 w))
             (eMul w (eMul w (eMul w (tY0 w) (tY0 w)) (eMul w (tX0 w) (tX0 w))) (tZ0 w)))
       (eMul w (eMul w (tY0 w) (tX0 w)) (eMul w (tZ0 w) (tZ0 w)))

private theorem tZ0_fst (w : Fin B3.dim → Fin B3.dim → Fin 3) : (tZ0 w).1 = gZ0 := vComm_gX0_gY0
private theorem tZ1_fst (w : Fin B3.dim → Fin B3.dim → Fin 3) : (tZ1 w).1 = gZ1 := by
  unfold tZ1 eAdd eSub eComm eMul; dsimp only
  rw [tZ0_fst]
  exact vZ1_formula

private def relExpr (r : Fin 13) (w : Fin B3.dim → Fin B3.dim → Fin 3) : E3 :=
  match r with
  | ⟨0, _⟩ => eMul w (eMul w (tX0 w) (tX0 w)) (tX0 w)
  | ⟨1, _⟩ => eMul w (eMul w (tY0 w) (tY0 w)) (tY0 w)
  | ⟨2, _⟩ => eMul w (eMul w (tX1 w) (tX1 w)) (tX1 w)
  | ⟨3, _⟩ => eMul w (eMul w (tY1 w) (tY1 w)) (tY1 w)
  | ⟨4, _⟩ => eMul w (eMul w (tZ1 w) (tZ1 w)) (tZ1 w)
  | ⟨5, _⟩ => eComm w (tX0 w) (tX1 w)
  | ⟨6, _⟩ => eComm w (tY0 w) (tY1 w)
  | ⟨7, _⟩ => eSub (eComm w (tX0 w) (tY1 w)) (eSmul ⟨2, by decide⟩ (eMul w (eMul w (tY0 w) (tY0 w)) (tZ0 w)))
  | ⟨8, _⟩ => eSub (eComm w (tX1 w) (tY0 w)) (eSmul ⟨2, by decide⟩ (eMul w (eMul w (tX0 w) (tX0 w)) (tZ0 w)))
  | ⟨9, _⟩ => eComm w (tX0 w) (tZ0 w)
  | ⟨10, _⟩ => eComm w (tY0 w) (tZ0 w)
  | ⟨11, _⟩ => eComm w (tX1 w) (tZ1 w)
  | ⟨12, _⟩ => eComm w (tY1 w) (tZ1 w)

private theorem relExpr_linear (r : Fin 13) : IsLinearExpr (relExpr r) := by
  have hX0 : IsLinearExpr tX0 := isLinearExpr_const gX0
  have hY0 : IsLinearExpr tY0 := isLinearExpr_const gY0
  have hX1 : IsLinearExpr tX1 := isLinearExpr_const gX1
  have hY1 : IsLinearExpr tY1 := isLinearExpr_const gY1
  have hZ0 : IsLinearExpr tZ0 := isLinearExpr_comm hX0 hY0
  have hZ1 : IsLinearExpr tZ1 :=
    isLinearExpr_add
      (isLinearExpr_sub (isLinearExpr_comm hX1 hY1)
        (isLinearExpr_mul (isLinearExpr_mul (isLinearExpr_mul hY0 hY0) (isLinearExpr_mul hX0 hX0)) hZ0))
      (isLinearExpr_mul (isLinearExpr_mul hY0 hX0) (isLinearExpr_mul hZ0 hZ0))
  match r with
  | ⟨0, _⟩ => exact isLinearExpr_mul (isLinearExpr_mul hX0 hX0) hX0
  | ⟨1, _⟩ => exact isLinearExpr_mul (isLinearExpr_mul hY0 hY0) hY0
  | ⟨2, _⟩ => exact isLinearExpr_mul (isLinearExpr_mul hX1 hX1) hX1
  | ⟨3, _⟩ => exact isLinearExpr_mul (isLinearExpr_mul hY1 hY1) hY1
  | ⟨4, _⟩ => exact isLinearExpr_mul (isLinearExpr_mul hZ1 hZ1) hZ1
  | ⟨5, _⟩ => exact isLinearExpr_comm hX0 hX1
  | ⟨6, _⟩ => exact isLinearExpr_comm hY0 hY1
  | ⟨7, _⟩ => exact isLinearExpr_sub (isLinearExpr_comm hX0 hY1) (isLinearExpr_smul _ (isLinearExpr_mul (isLinearExpr_mul hY0 hY0) hZ0))
  | ⟨8, _⟩ => exact isLinearExpr_sub (isLinearExpr_comm hX1 hY0) (isLinearExpr_smul _ (isLinearExpr_mul (isLinearExpr_mul hX0 hX0) hZ0))
  | ⟨9, _⟩ => exact isLinearExpr_comm hX0 hZ0
  | ⟨10, _⟩ => exact isLinearExpr_comm hY0 hZ0
  | ⟨11, _⟩ => exact isLinearExpr_comm hX1 hZ1
  | ⟨12, _⟩ => exact isLinearExpr_comm hY1 hZ1

private theorem relExpr_fst (r : Fin 13) (w : Fin B3.dim → Fin B3.dim → Fin 3) :
    (relExpr r w).1 = vZero := by
  match r with
  | ⟨0, _⟩ => exact vRel_0
  | ⟨1, _⟩ => exact vRel_1
  | ⟨2, _⟩ => exact vRel_2
  | ⟨3, _⟩ => exact vRel_3
  | ⟨4, _⟩ => unfold relExpr eMul; dsimp only; rw [tZ1_fst]; exact vRel_4
  | ⟨5, _⟩ => exact vRel_5
  | ⟨6, _⟩ => exact vRel_6
  | ⟨7, _⟩ => unfold relExpr eSub eComm eSmul eMul; dsimp only; rw [tZ0_fst]; exact vRel_7
  | ⟨8, _⟩ => unfold relExpr eSub eComm eSmul eMul; dsimp only; rw [tZ0_fst]; exact vRel_8
  | ⟨9, _⟩ => unfold relExpr eComm eSub eMul; dsimp only; rw [tZ0_fst]; exact vRel_9
  | ⟨10, _⟩ => unfold relExpr eComm eSub eMul; dsimp only; rw [tZ0_fst]; exact vRel_10
  | ⟨11, _⟩ => unfold relExpr eComm eSub eMul; dsimp only; rw [tZ1_fst]; exact vRel_11
  | ⟨12, _⟩ => unfold relExpr eComm eSub eMul; dsimp only; rw [tZ1_fst]; exact vRel_12

/-! ### PBW Span Closure in `E3` and Proof of `ext2DimAtMost_BStar3` -/

private def ePow3 (w : Fin B3.dim → Fin B3.dim → Fin 3) (x : E3) : Fin 3 → E3
  | ⟨0, _⟩ => eOne
  | ⟨1, _⟩ => x
  | ⟨2, _⟩ => eMul w x x

private theorem ePow3_fst (w : Fin B3.dim → Fin B3.dim → Fin 3) (x : E3) (k : Fin 3) :
    (ePow3 w x k).1 = vPow3 x.1 k := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

private def ePBW (w : Fin B3.dim → Fin B3.dim → Fin 3)
    (j0 j1 i0 i1 k0 k1 : Fin 3) : E3 :=
  eMul w (eMul w (eMul w (ePow3 w (tY0 w) j0) (ePow3 w (tY1 w) j1))
                 (eMul w (ePow3 w (tX0 w) i0) (ePow3 w (tX1 w) i1)))
         (eMul w (ePow3 w (tZ0 w) k0) (ePow3 w (tZ1 w) k1))

private theorem ePBW_fst (w : Fin B3.dim → Fin B3.dim → Fin 3)
    (j0 j1 i0 i1 k0 k1 : Fin 3) :
    (ePBW w j0 j1 i0 i1 k0 k1).1 =
    vSmul (pbwCoeff j0 j1 i0 i1 k0 k1)
          (eB ⟨i0.val + 3 * i1.val, by omega⟩ ⟨j0.val + 3 * j1.val, by omega⟩ ⟨k0.val + 3 * k1.val, by omega⟩) := by
  unfold ePBW eMul; dsimp only
  rw [ePow3_fst, ePow3_fst, ePow3_fst, ePow3_fst, ePow3_fst, ePow3_fst, tZ0_fst, tZ1_fst]
  exact vPBW_eq j0 j1 i0 i1 k0 k1

private def eBasis (w : Fin B3.dim → Fin B3.dim → Fin 3) (m : Fin B3.dim) : E3 :=
  let i := (monI m).val
  let j := (monJ h9_0 m).val
  let k := (monK h9_0 m).val
  let i0 : Fin 3 := ⟨i % 3, Nat.mod_lt _ hp3_0⟩
  let i1 : Fin 3 := ⟨i / 3, by have := (monI m).isLt; omega⟩
  let j0 : Fin 3 := ⟨j % 3, Nat.mod_lt _ hp3_0⟩
  let j1 : Fin 3 := ⟨j / 3, by have := (monJ h9_0 m).isLt; omega⟩
  let k0 : Fin 3 := ⟨k % 3, Nat.mod_lt _ hp3_0⟩
  let k1 : Fin 3 := ⟨k / 3, by have := (monK h9_0 m).isLt; omega⟩
  eSmul (pbwCoeff j0 j1 i0 i1 k0 k1) (ePBW w j0 j1 i0 i1 k0 k1)

private theorem eBasis_fst (w : Fin B3.dim → Fin B3.dim → Fin 3) (m : Fin B3.dim) :
    (eBasis w m).1 = eIdx m := by
  unfold eBasis eSmul; dsimp only
  rw [ePBW_fst, vSmul_smul, pbwCoeff_sq, vSmul_one]
  unfold eB idx9
  apply congrArg eIdx
  have h1 : (⟨(monI m).val % 3 + 3 * ((monI m).val / 3), by have := (monI m).isLt; omega⟩ : Fin (3 * 3)) = monI m :=
    Fin.ext (by dsimp only; rw [Nat.add_comm]; exact Nat.div_add_mod _ 3)
  have h2 : (⟨(monJ h9_0 m).val % 3 + 3 * ((monJ h9_0 m).val / 3), by have := (monJ h9_0 m).isLt; omega⟩ : Fin (3 * 3)) = monJ h9_0 m :=
    Fin.ext (by dsimp only; rw [Nat.add_comm]; exact Nat.div_add_mod _ 3)
  have h3 : (⟨(monK h9_0 m).val % 3 + 3 * ((monK h9_0 m).val / 3), by have := (monK h9_0 m).isLt; omega⟩ : Fin (3 * 3)) = monK h9_0 m :=
    Fin.ext (by dsimp only; rw [Nat.add_comm]; exact Nat.div_add_mod _ 3)
  rw [h1, h2, h3, monIdx_eta h9_0 m]

private theorem eBasis_unit_snd (w : Fin B3.dim → Fin B3.dim → Fin 3)
    (haug : InAug2 hp3_0 B3 w) :
    (eBasis w B3.unitIdx).2 = fpZero hp3_0 := by
  unfold eBasis ePBW
  have hi : (monI B3.unitIdx).val = 0 := by unfold B3 BStar heisenbergCoalg; dsimp only; rw [monI_monIdx]
  have hj : (monJ h9_0 B3.unitIdx).val = 0 := by unfold B3 BStar heisenbergCoalg; dsimp only; rw [monJ_monIdx]
  have hk : (monK h9_0 B3.unitIdx).val = 0 := by unfold B3 BStar heisenbergCoalg; dsimp only; rw [monK_monIdx]
  dsimp only
  simp only [hi, hj, hk, Nat.zero_mod, Nat.zero_div, ePow3, eMul_one_left w haug]
  exact fpMul_zero hp3_0 _

private def eSum {n : Nat} (f : Fin n → E3) : E3 :=
  (fun m => fpSum hp3_0 (fun i => (f i).1 m), fpSum hp3_0 (fun i => (f i).2))

private def InSpanS (w : Fin B3.dim → Fin B3.dim → Fin 3) (x : E3) : Prop :=
  ∃ f : Fin B3.dim → Fin 3, x = eSum (fun m => eSmul (f m) (eBasis w m))

private theorem inSpanS_eZero (w : Fin B3.dim → Fin B3.dim → Fin 3) : InSpanS w eZero := by
  refine ⟨fun _ => fpZero hp3_0, ?_⟩
  apply Prod.ext
  · funext m; unfold eSum eSmul eZero vZero; dsimp only
    exact (fpSum_eq_zero hp3_0 (fun _ => fpZero_mul hp3_0 _)).symm
  · unfold eSum eSmul eZero; dsimp only
    exact (fpSum_eq_zero hp3_0 (fun _ => fpZero_mul hp3_0 _)).symm

private theorem inSpanS_add {w : Fin B3.dim → Fin B3.dim → Fin 3} {x y : E3}
    (hx : InSpanS w x) (hy : InSpanS w y) : InSpanS w (eAdd x y) := by
  obtain ⟨fx, rfl⟩ := hx; obtain ⟨fy, rfl⟩ := hy
  refine ⟨fun m => fpAdd (fx m) (fy m), ?_⟩
  apply Prod.ext
  · funext m; unfold eAdd eSum eSmul vAdd vSmul; dsimp only
    rw [← fpSum_add]; apply fpSum_congr; intro a; rw [fpAdd_mul]
  · unfold eAdd eSum eSmul; dsimp only
    rw [← fpSum_add]; apply fpSum_congr; intro a; rw [fpAdd_mul]

private theorem inSpanS_smul {w : Fin B3.dim → Fin B3.dim → Fin 3} (c : Fin 3) {x : E3}
    (hx : InSpanS w x) : InSpanS w (eSmul c x) := by
  obtain ⟨fx, rfl⟩ := hx
  refine ⟨fun m => fpMul c (fx m), ?_⟩
  apply Prod.ext
  · funext m; unfold eSum eSmul vSmul; dsimp only
    rw [← fpSum_mul_left]; apply fpSum_congr; intro a; rw [fpMul_assoc]
  · unfold eSum eSmul; dsimp only
    rw [← fpSum_mul_left]; apply fpSum_congr; intro a; rw [fpMul_assoc]

private theorem inSpanS_sub {w : Fin B3.dim → Fin B3.dim → Fin 3} {x y : E3}
    (hx : InSpanS w x) (hy : InSpanS w y) : InSpanS w (eSub x y) := by
  rw [eSub_eq_add_two]; exact inSpanS_add hx (inSpanS_smul _ hy)

private theorem inSpanS_eBasis (w : Fin B3.dim → Fin B3.dim → Fin 3) (m : Fin B3.dim) :
    InSpanS w (eBasis w m) := by
  refine ⟨fun a => if a = m then fpOne hp3_1 else fpZero hp3_0, ?_⟩
  apply Prod.ext
  · funext k; unfold eSum eSmul vSmul; dsimp only
    rw [fpSum_single hp3_0 m]
    · rw [if_pos rfl, fpOne_mul hp3_1]
    · intro a ha; rw [if_neg ha, fpZero_mul]
  · unfold eSum eSmul; dsimp only
    rw [fpSum_single hp3_0 m]
    · rw [if_pos rfl, fpOne_mul hp3_1]
    · intro a ha; rw [if_neg ha, fpZero_mul]

private theorem inSpanS_ePBW (w : Fin B3.dim → Fin B3.dim → Fin 3)
    (j0 j1 i0 i1 k0 k1 : Fin 3) : InSpanS w (ePBW w j0 j1 i0 i1 k0 k1) := by
  let m : Fin B3.dim := idx9 ⟨i0.val + 3 * i1.val, by omega⟩ ⟨j0.val + 3 * j1.val, by omega⟩ ⟨k0.val + 3 * k1.val, by omega⟩
  have hm : eBasis w m = eSmul (pbwCoeff j0 j1 i0 i1 k0 k1) (ePBW w j0 j1 i0 i1 k0 k1) := by
    unfold eBasis; dsimp only
    have hi : (monI m).val = i0.val + 3 * i1.val := monI_idx9 _ _ _
    have hj : (monJ h9_0 m).val = j0.val + 3 * j1.val := monJ_idx9 _ _ _
    have hk : (monK h9_0 m).val = k0.val + 3 * k1.val := monK_idx9 _ _ _
    have hfi0 : (⟨(monI m).val % 3, Nat.mod_lt _ hp3_0⟩ : Fin 3) = i0 := Fin.ext (by dsimp only; omega)
    have hfi1 : (⟨(monI m).val / 3, by have := (monI m).isLt; omega⟩ : Fin 3) = i1 := Fin.ext (by dsimp only; omega)
    have hfj0 : (⟨(monJ h9_0 m).val % 3, Nat.mod_lt _ hp3_0⟩ : Fin 3) = j0 := Fin.ext (by dsimp only; omega)
    have hfj1 : (⟨(monJ h9_0 m).val / 3, by have := (monJ h9_0 m).isLt; omega⟩ : Fin 3) = j1 := Fin.ext (by dsimp only; omega)
    have hfk0 : (⟨(monK h9_0 m).val % 3, Nat.mod_lt _ hp3_0⟩ : Fin 3) = k0 := Fin.ext (by dsimp only; omega)
    have hfk1 : (⟨(monK h9_0 m).val / 3, by have := (monK h9_0 m).isLt; omega⟩ : Fin 3) = k1 := Fin.ext (by dsimp only; omega)
    rw [hfi0, hfi1, hfj0, hfj1, hfk0, hfk1]
  have hrec : ePBW w j0 j1 i0 i1 k0 k1 = eSmul (pbwCoeff j0 j1 i0 i1 k0 k1) (eBasis w m) := by
    rw [hm, eSmul_smul, pbwCoeff_sq, eSmul_one]
  rw [hrec]
  exact inSpanS_smul _ (inSpanS_eBasis w m)

private theorem eMul_eSum_right {n : Nat} (w : Fin B3.dim → Fin B3.dim → Fin 3)
    (a : E3) (f : Fin n → E3) :
    eMul w a (eSum f) = eSum (fun i => eMul w a (f i)) := by
  induction n with
  | zero =>
    have h0 : eSum f = eZero := Prod.ext (funext fun _ => rfl) rfl
    have h1 : eSum (fun i : Fin 0 => eMul w a (f i)) = eZero := Prod.ext (funext fun _ => rfl) rfl
    rw [h0, h1, eMul_zero_right]
  | succ k ih =>
    have h0 : eSum f = eAdd (f ⟨0, Nat.zero_lt_succ k⟩) (eSum (fun i : Fin k => f i.succ)) :=
      Prod.ext (funext fun _ => rfl) rfl
    have h1 : eSum (fun i : Fin (k + 1) => eMul w a (f i)) =
        eAdd (eMul w a (f ⟨0, Nat.zero_lt_succ k⟩)) (eSum (fun i : Fin k => eMul w a (f i.succ))) :=
      Prod.ext (funext fun _ => rfl) rfl
    rw [h0, h1, eMul_add_right, ih (fun i => f i.succ)]

private theorem inSpanS_mul_left_of_pbw {w : Fin B3.dim → Fin B3.dim → Fin 3} (a : E3)
    (hpbw : ∀ j0 j1 i0 i1 k0 k1 : Fin 3, InSpanS w (eMul w a (ePBW w j0 j1 i0 i1 k0 k1))) :
    ∀ x, InSpanS w x → InSpanS w (eMul w a x) := by
  intro x hx
  obtain ⟨f, hf⟩ := hx
  rw [hf, eMul_eSum_right]
  -- Prove by induction on n that finite sum of InSpanS elements is in InSpanS
  have hsum : ∀ {n : Nat} (g : Fin n → E3), (∀ i, InSpanS w (g i)) → InSpanS w (eSum g) := by
    intro n; induction n with
    | zero =>
      intro g _
      have hz : eSum g = eZero := by
        apply Prod.ext
        · funext m; rfl
        · rfl
      rw [hz]; exact inSpanS_eZero w
    | succ k ih =>
      intro g hg
      have hsplit : eSum g = eAdd (g ⟨0, Nat.zero_lt_succ k⟩) (eSum (fun i : Fin k => g i.succ)) := by
        apply Prod.ext
        · funext m; rfl
        · rfl
      rw [hsplit]
      exact inSpanS_add (hg ⟨0, Nat.zero_lt_succ k⟩) (ih (fun i => g i.succ) (fun i => hg i.succ))
  apply hsum; intro m
  rw [eMul_smul_right]
  apply inSpanS_smul
  unfold eBasis
  rw [eMul_smul_right]
  exact inSpanS_smul _ (hpbw _ _ _ _ _ _)

private theorem inSpanS_snd_eq {w : Fin B3.dim → Fin B3.dim → Fin 3} {x : E3}
    (hx : InSpanS w x) :
    x.2 = fpSum hp3_0 (fun m => fpMul (x.1 m) (eBasis w m).2) := by
  obtain ⟨f, rfl⟩ := hx
  have hf : ∀ m, (eSum (fun a => eSmul (f a) (eBasis w a))).1 m = f m := by
    intro m; unfold eSum eSmul vSmul; dsimp only
    rw [fpSum_single hp3_0 m]
    · rw [eBasis_fst, eIdx, if_pos rfl, fpMul_one]
    · intro a ha; rw [eBasis_fst, eIdx, if_neg (fun h => ha h.symm), fpMul_zero]
  have hcongr : fpSum hp3_0 (fun m => fpMul (f m) (eBasis w m).2) =
      fpSum hp3_0 (fun m => fpMul ((eSum (fun a => eSmul (f a) (eBasis w a))).1 m) (eBasis w m).2) :=
    fpSum_congr hp3_0 (fun m => by rw [hf m])
  exact hcongr

private theorem ext2DimAtMost_BStar3 :
    Ext2DimAtMost hp3_1 B3 13 := by
  refine ⟨fun w r => (relExpr r w).2, ?_, ?_, ?_⟩
  · intro w1 w2 r; exact (relExpr_linear r).2.1 w1 w2
  · intro c w r; exact (relExpr_linear r).2.2 c w
  · intro w hcoc hPhi
    have hR : ∀ r : Fin 13, relExpr r w = eZero := by
      intro r; apply Prod.ext
      · exact relExpr_fst r w
      · exact hPhi r
    let X0 := tX0 w; let Y0 := tY0 w; let X1 := tX1 w; let Y1 := tY1 w
    let Z0 := tZ0 w; let Z1 := tZ1 w
    have hX0_3 : eMul w (eMul w X0 X0) X0 = eZero := hR ⟨0, by decide⟩
    have hY0_3 : eMul w (eMul w Y0 Y0) Y0 = eZero := hR ⟨1, by decide⟩
    have hX1_3 : eMul w (eMul w X1 X1) X1 = eZero := hR ⟨2, by decide⟩
    have hY1_3 : eMul w (eMul w Y1 Y1) Y1 = eZero := hR ⟨3, by decide⟩
    have hZ1_3 : eMul w (eMul w Z1 Z1) Z1 = eZero := hR ⟨4, by decide⟩
    have hX0X1 : eComm w X0 X1 = eZero := hR ⟨5, by decide⟩
    have hY0Y1 : eComm w Y0 Y1 = eZero := hR ⟨6, by decide⟩
    have hX0Y1 : eComm w X0 Y1 = eSmul ⟨2, by decide⟩ (eMul w (eMul w Y0 Y0) Z0) :=
      (eSub_eq_zero_iff _ _).mp (hR ⟨7, by decide⟩)
    have hX1Y0 : eComm w X1 Y0 = eSmul ⟨2, by decide⟩ (eMul w (eMul w X0 X0) Z0) :=
      (eSub_eq_zero_iff _ _).mp (hR ⟨8, by decide⟩)
    have hX0Z0 : eComm w X0 Z0 = eZero := hR ⟨9, by decide⟩
    have hY0Z0 : eComm w Y0 Z0 = eZero := hR ⟨10, by decide⟩
    have hX1Z1 : eComm w X1 Z1 = eZero := hR ⟨11, by decide⟩
    have hY1Z1 : eComm w Y1 Z1 = eZero := hR ⟨12, by decide⟩
    -- Commutation rewrite helpers
    have hswap_X0X1 : eMul w X0 X1 = eMul w X1 X0 := (eComm_eq_zero_iff w X0 X1).mp hX0X1
    have hswap_Y0Y1 : eMul w Y0 Y1 = eMul w Y1 Y0 := (eComm_eq_zero_iff w Y0 Y1).mp hY0Y1
    have hswap_X0Z0 : eMul w X0 Z0 = eMul w Z0 X0 := (eComm_eq_zero_iff w X0 Z0).mp hX0Z0
    have hswap_Y0Z0 : eMul w Y0 Z0 = eMul w Z0 Y0 := (eComm_eq_zero_iff w Y0 Z0).mp hY0Z0
    have hswap_X1Z1 : eMul w X1 Z1 = eMul w Z1 X1 := (eComm_eq_zero_iff w X1 Z1).mp hX1Z1
    have hswap_Y1Z1 : eMul w Y1 Z1 = eMul w Z1 Y1 := (eComm_eq_zero_iff w Y1 Z1).mp hY1Z1
    have hX0Y0_eq : eMul w X0 Y0 = eAdd (eMul w Y0 X0) Z0 := by
      have h : eSub (eMul w X0 Y0) (eMul w Y0 X0) = Z0 := rfl
      rw [← h]; apply Prod.ext
      · funext m; unfold eAdd eSub vAdd vSub; dsimp only
        generalize (eMul w X0 Y0).1 m = a; generalize (eMul w Y0 X0).1 m = b; revert a b; decide
      · unfold eAdd eSub; dsimp only
        generalize (eMul w X0 Y0).2 = a; generalize (eMul w Y0 X0).2 = b; revert a b; decide
    have hX0_comm_X0sq : eComm w X0 (eMul w X0 X0) = eZero := by
      rw [eComm_mul_right w hcoc, eComm_self, eMul_zero_left, eMul_zero_right, eAdd_zero]
    have hY0_comm_Y0sq : eComm w Y0 (eMul w Y0 Y0) = eZero := by
      rw [eComm_mul_right w hcoc, eComm_self, eMul_zero_left, eMul_zero_right, eAdd_zero]
    -- Derived relation 1: [X1, Z0] = 0
    have hX1Z0 : eComm w X1 Z0 = eZero := by
      change eComm w X1 (eComm w X0 Y0) = eZero
      rw [eComm_jacobi w hcoc, eComm_anticomm w X0 X1, hX0X1, eSmul_eZero, eComm_zero_left, eZero_add]
      rw [hX1Y0, eComm_smul_right, eComm_mul_right w hcoc, hX0_comm_X0sq, hX0Z0,
          eMul_zero_left, eMul_zero_right, eAdd_zero, eSmul_eZero]
    have hswap_X1Z0 : eMul w X1 Z0 = eMul w Z0 X1 := (eComm_eq_zero_iff w X1 Z0).mp hX1Z0
    -- Derived relation 2: [Y1, Z0] = 0
    have hY1Z0 : eComm w Y1 Z0 = eZero := by
      change eComm w Y1 (eComm w X0 Y0) = eZero
      rw [eComm_jacobi w hcoc, eComm_anticomm w Y0 Y1, hY0Y1, eSmul_eZero, eComm_zero_right, eAdd_zero]
      rw [eComm_anticomm w X0 Y1, hX0Y1, eSmul_smul]
      have h22 : fpMul (⟨2, by decide⟩ : Fin 3) ⟨2, by decide⟩ = fpOne hp3_1 := by decide
      rw [h22, eSmul_one, eComm_mul_left w hcoc, eComm_anticomm w Y0 (eMul w Y0 Y0), hY0_comm_Y0sq, eSmul_eZero,
          eComm_anticomm w Y0 Z0, hY0Z0, eSmul_eZero, eMul_zero_left, eMul_zero_right, eAdd_zero]
    have hswap_Y1Z0 : eMul w Y1 Z0 = eMul w Z0 Y1 := (eComm_eq_zero_iff w Y1 Z0).mp hY1Z0
    -- Helper: X0^2 Y0 = Y0 X0^2 + 2 X0 Z0
    have hX0sq_Y0 : eMul w (eMul w X0 X0) Y0 = eAdd (eMul w Y0 (eMul w X0 X0)) (eSmul ⟨2, by decide⟩ (eMul w X0 Z0)) := by
      calc eMul w (eMul w X0 X0) Y0
          = eMul w X0 (eMul w X0 Y0) := eMul_assoc w hcoc _ _ _
        _ = eMul w X0 (eAdd (eMul w Y0 X0) Z0) := by rw [hX0Y0_eq]
        _ = eAdd (eMul w (eMul w X0 Y0) X0) (eMul w X0 Z0) := by rw [eMul_add_right, ← eMul_assoc w hcoc]
        _ = eAdd (eMul w (eAdd (eMul w Y0 X0) Z0) X0) (eMul w X0 Z0) := by rw [hX0Y0_eq]
        _ = eAdd (eAdd (eMul w Y0 (eMul w X0 X0)) (eMul w X0 Z0)) (eMul w X0 Z0) := by
              rw [eMul_add_left, eMul_assoc w hcoc, ← hswap_X0Z0]
        _ = eAdd (eMul w Y0 (eMul w X0 X0)) (eSmul ⟨2, by decide⟩ (eMul w X0 Z0)) := by
              rw [eAdd_assoc]; apply congrArg (eAdd _)
              apply Prod.ext
              · funext m; unfold eAdd eSmul vAdd vSmul; dsimp only
                generalize (eMul w X0 Z0).1 m = a; revert a; decide
              · unfold eAdd eSmul; dsimp only
                generalize (eMul w X0 Z0).2 = a; revert a; decide
    -- Helper: X0 Y0^2 = Y0^2 X0 + 2 Y0 Z0
    have hX0_Y0sq : eMul w X0 (eMul w Y0 Y0) = eAdd (eMul w (eMul w Y0 Y0) X0) (eSmul ⟨2, by decide⟩ (eMul w Y0 Z0)) := by
      calc eMul w X0 (eMul w Y0 Y0)
          = eMul w (eMul w X0 Y0) Y0 := (eMul_assoc w hcoc _ _ _).symm
        _ = eMul w (eAdd (eMul w Y0 X0) Z0) Y0 := by rw [hX0Y0_eq]
        _ = eAdd (eMul w Y0 (eMul w X0 Y0)) (eMul w Y0 Z0) := by rw [eMul_add_left, eMul_assoc w hcoc, ← hswap_Y0Z0]
        _ = eAdd (eMul w Y0 (eAdd (eMul w Y0 X0) Z0)) (eMul w Y0 Z0) := by rw [hX0Y0_eq]
        _ = eAdd (eAdd (eMul w (eMul w Y0 Y0) X0) (eMul w Y0 Z0)) (eMul w Y0 Z0) := by
              rw [eMul_add_right, ← eMul_assoc w hcoc]
        _ = eAdd (eMul w (eMul w Y0 Y0) X0) (eSmul ⟨2, by decide⟩ (eMul w Y0 Z0)) := by
              rw [eAdd_assoc]; apply congrArg (eAdd _)
              apply Prod.ext
              · funext m; unfold eAdd eSmul vAdd vSmul; dsimp only
                generalize (eMul w Y0 Z0).1 m = a; revert a; decide
              · unfold eAdd eSmul; dsimp only
                generalize (eMul w Y0 Z0).2 = a; revert a; decide
    -- Derived relation 3 (Dual Kudo Transgression): 0 = [X1, Y0^3] = Z0^3!
    have hZ0_3 : eMul w (eMul w Z0 Z0) Z0 = eZero := by
      have hkudo : eComm w X1 (eMul w (eMul w Y0 Y0) Y0) = eZero := by rw [hY0_3, eComm_zero_right]
      have hexp : eComm w X1 (eMul w (eMul w Y0 Y0) Y0) =
          eSmul ⟨2, by decide⟩ (eMul w (eAdd (eAdd (eMul w (eMul w X0 X0) (eMul w Y0 Y0))
                                                (eMul w (eMul w Y0 (eMul w X0 X0)) Y0))
                                          (eMul w (eMul w Y0 Y0) (eMul w X0 X0))) Z0) := by
        rw [eComm_mul_right w hcoc, eComm_mul_right w hcoc, hX1Y0]
        have h1 : eMul w (eMul w (eSmul ⟨2, by decide⟩ (eMul w (eMul w X0 X0) Z0)) Y0) Y0 =
            eSmul ⟨2, by decide⟩ (eMul w (eMul w (eMul w X0 X0) (eMul w Y0 Y0)) Z0) := by
          rw [eMul_smul_left, eMul_smul_left]; apply congrArg (eSmul _)
          calc eMul w (eMul w (eMul w (eMul w X0 X0) Z0) Y0) Y0
              = eMul w (eMul w (eMul w X0 X0) (eMul w Z0 Y0)) Y0 := by rw [eMul_assoc w hcoc (eMul w X0 X0)]
            _ = eMul w (eMul w (eMul w X0 X0) (eMul w Y0 Z0)) Y0 := by rw [← hswap_Y0Z0]
            _ = eMul w (eMul w (eMul w (eMul w X0 X0) Y0) Z0) Y0 := by rw [← eMul_assoc w hcoc (eMul w X0 X0)]
            _ = eMul w (eMul w (eMul w X0 X0) Y0) (eMul w Z0 Y0) := eMul_assoc w hcoc _ _ _
            _ = eMul w (eMul w (eMul w X0 X0) Y0) (eMul w Y0 Z0) := by rw [← hswap_Y0Z0]
            _ = eMul w (eMul w (eMul w (eMul w X0 X0) Y0) Y0) Z0 := (eMul_assoc w hcoc _ _ _).symm
            _ = eMul w (eMul w (eMul w X0 X0) (eMul w Y0 Y0)) Z0 := by rw [eMul_assoc w hcoc (eMul w X0 X0)]
        have h2 : eMul w (eMul w Y0 (eSmul ⟨2, by decide⟩ (eMul w (eMul w X0 X0) Z0))) Y0 =
            eSmul ⟨2, by decide⟩ (eMul w (eMul w (eMul w Y0 (eMul w X0 X0)) Y0) Z0) := by
          rw [eMul_smul_right, eMul_smul_left]; apply congrArg (eSmul _)
          calc eMul w (eMul w Y0 (eMul w (eMul w X0 X0) Z0)) Y0
              = eMul w (eMul w (eMul w Y0 (eMul w X0 X0)) Z0) Y0 := by rw [← eMul_assoc w hcoc Y0]
            _ = eMul w (eMul w Y0 (eMul w X0 X0)) (eMul w Z0 Y0) := eMul_assoc w hcoc _ _ _
            _ = eMul w (eMul w Y0 (eMul w X0 X0)) (eMul w Y0 Z0) := by rw [← hswap_Y0Z0]
            _ = eMul w (eMul w (eMul w Y0 (eMul w X0 X0)) Y0) Z0 := (eMul_assoc w hcoc _ _ _).symm
        have h3 : eMul w (eMul w Y0 Y0) (eSmul ⟨2, by decide⟩ (eMul w (eMul w X0 X0) Z0)) =
            eSmul ⟨2, by decide⟩ (eMul w (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) Z0) := by
          rw [eMul_smul_right, ← eMul_assoc w hcoc]
        rw [eMul_add_left, h1, h2, h3, eMul_add_left, eMul_add_left, eSmul_add, eSmul_add]
      have hterm2 : eMul w (eMul w Y0 (eMul w X0 X0)) Y0 =
          eAdd (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) (eSmul ⟨2, by decide⟩ (eMul w (eMul w Y0 X0) Z0)) := by
        calc eMul w (eMul w Y0 (eMul w X0 X0)) Y0
            = eMul w Y0 (eMul w (eMul w X0 X0) Y0) := eMul_assoc w hcoc _ _ _
          _ = eMul w Y0 (eAdd (eMul w Y0 (eMul w X0 X0)) (eSmul ⟨2, by decide⟩ (eMul w X0 Z0))) := by rw [hX0sq_Y0]
          _ = eAdd (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) (eSmul ⟨2, by decide⟩ (eMul w (eMul w Y0 X0) Z0)) := by
                rw [eMul_add_right, ← eMul_assoc w hcoc Y0, eMul_smul_right, ← eMul_assoc w hcoc Y0]
      have hterm1 : eMul w (eMul w X0 X0) (eMul w Y0 Y0) =
          eAdd (eAdd (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) (eMul w (eMul w Y0 X0) Z0)) (eSmul ⟨2, by decide⟩ (eMul w Z0 Z0)) := by
        calc eMul w (eMul w X0 X0) (eMul w Y0 Y0)
            = eMul w (eMul w (eMul w X0 X0) Y0) Y0 := (eMul_assoc w hcoc _ _ _).symm
          _ = eMul w (eAdd (eMul w Y0 (eMul w X0 X0)) (eSmul ⟨2, by decide⟩ (eMul w X0 Z0))) Y0 := by rw [hX0sq_Y0]
          _ = eAdd (eMul w (eMul w Y0 (eMul w X0 X0)) Y0) (eSmul ⟨2, by decide⟩ (eMul w (eMul w X0 Z0) Y0)) := by
                rw [eMul_add_left, eMul_smul_left]
          _ = eAdd (eAdd (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) (eSmul ⟨2, by decide⟩ (eMul w (eMul w Y0 X0) Z0)))
                   (eSmul ⟨2, by decide⟩ (eMul w (eAdd (eMul w Y0 X0) Z0) Z0)) := by
                rw [hterm2]; apply congrArg (eAdd _); apply congrArg (eSmul _)
                rw [eMul_assoc w hcoc X0, ← hswap_Y0Z0, ← eMul_assoc w hcoc X0, hX0Y0_eq]
          _ = eAdd (eAdd (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) (eSmul ⟨2, by decide⟩ (eMul w (eMul w Y0 X0) Z0)))
                   (eAdd (eSmul ⟨2, by decide⟩ (eMul w (eMul w Y0 X0) Z0)) (eSmul ⟨2, by decide⟩ (eMul w Z0 Z0))) := by
                rw [eMul_add_left, eSmul_add]
          _ = eAdd (eAdd (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) (eMul w (eMul w Y0 X0) Z0)) (eSmul ⟨2, by decide⟩ (eMul w Z0 Z0)) := by
                apply Prod.ext
                · funext m; unfold eAdd eSmul vAdd vSmul; dsimp only
                  generalize (eMul w (eMul w Y0 Y0) (eMul w X0 X0)).1 m = a
                  generalize (eMul w (eMul w Y0 X0) Z0).1 m = b
                  generalize (eMul w Z0 Z0).1 m = c
                  revert a b c; decide
                · unfold eAdd eSmul; dsimp only
                  generalize (eMul w (eMul w Y0 Y0) (eMul w X0 X0)).2 = a
                  generalize (eMul w (eMul w Y0 X0) Z0).2 = b
                  generalize (eMul w Z0 Z0).2 = c
                  revert a b c; decide
      have hsum3 : eAdd (eAdd (eMul w (eMul w X0 X0) (eMul w Y0 Y0)) (eMul w (eMul w Y0 (eMul w X0 X0)) Y0)) (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) =
          eSmul ⟨2, by decide⟩ (eMul w Z0 Z0) := by
        rw [hterm1, hterm2]
        apply Prod.ext
        · funext m; unfold eAdd eSmul vAdd vSmul; dsimp only
          generalize (eMul w (eMul w Y0 Y0) (eMul w X0 X0)).1 m = a
          generalize (eMul w (eMul w Y0 X0) Z0).1 m = b
          generalize (eMul w Z0 Z0).1 m = c
          revert a b c; decide
        · unfold eAdd eSmul; dsimp only
          generalize (eMul w (eMul w Y0 Y0) (eMul w X0 X0)).2 = a
          generalize (eMul w (eMul w Y0 X0) Z0).2 = b
          generalize (eMul w Z0 Z0).2 = c
          revert a b c; decide
      rw [hexp, hsum3, eMul_smul_left, eSmul_smul] at hkudo
      have h22 : fpMul (⟨2, by decide⟩ : Fin 3) ⟨2, by decide⟩ = fpOne hp3_1 := by decide
      rw [h22, eSmul_one] at hkudo
      exact hkudo
    -- Derived relation 4: [X0, Z1] = 0
    have hX0Z1 : eComm w X0 Z1 = eZero := by
      have hA : eComm w X0 (eComm w X1 Y1) = eSmul ⟨2, by decide⟩ (eMul w (eMul w (eMul w Y0 (eMul w X0 X0)) Z0) Z0) := by
        rw [eComm_jacobi w hcoc, hX0X1, eComm_zero_left, eZero_add, hX0Y1, eComm_smul_right,
            eComm_mul_right w hcoc, hX1Z0, eMul_zero_right, eAdd_zero, eComm_mul_right w hcoc, hX1Y0]
        have hl1 : eMul w (eMul w (eSmul ⟨2, by decide⟩ (eMul w (eMul w X0 X0) Z0)) Y0) Z0 =
            eSmul ⟨2, by decide⟩ (eMul w (eMul w (eMul w (eMul w X0 X0) Y0) Z0) Z0) := by
          rw [eMul_smul_left, eMul_smul_left]; apply congrArg (eSmul _)
          rw [eMul_assoc w hcoc (eMul w X0 X0), ← hswap_Y0Z0, ← eMul_assoc w hcoc (eMul w X0 X0)]
        have hl2 : eMul w (eMul w Y0 (eSmul ⟨2, by decide⟩ (eMul w (eMul w X0 X0) Z0))) Z0 =
            eSmul ⟨2, by decide⟩ (eMul w (eMul w (eMul w Y0 (eMul w X0 X0)) Z0) Z0) := by
          rw [eMul_smul_right, eMul_smul_left, ← eMul_assoc w hcoc Y0]
        rw [eMul_add_left, hl1, hl2, ← eSmul_add, eSmul_smul]
        have h22 : fpMul (⟨2, by decide⟩ : Fin 3) ⟨2, by decide⟩ = fpOne hp3_1 := by decide
        rw [h22, eSmul_one, hX0sq_Y0, eMul_add_left, eMul_add_left, eMul_smul_left, eMul_smul_left]
        have hZ3term : eMul w (eMul w (eMul w X0 Z0) Z0) Z0 = eZero := by
          rw [eMul_assoc w hcoc X0, eMul_assoc w hcoc X0, hZ0_3, eMul_zero_right]
        rw [hZ3term, eSmul_eZero, eAdd_zero]
        apply Prod.ext
        · funext m; unfold eAdd eSmul vAdd vSmul; dsimp only
          generalize (eMul w (eMul w (eMul w Y0 (eMul w X0 X0)) Z0) Z0).1 m = a; revert a; decide
        · unfold eAdd eSmul; dsimp only
          generalize (eMul w (eMul w (eMul w Y0 (eMul w X0 X0)) Z0) Z0).2 = a; revert a; decide
      have hB : eComm w X0 (eMul w (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) Z0) =
          eSmul ⟨2, by decide⟩ (eMul w (eMul w (eMul w Y0 (eMul w X0 X0)) Z0) Z0) := by
        rw [eComm_mul_right w hcoc, hX0Z0, eMul_zero_right, eAdd_zero,
            eComm_mul_right w hcoc, hX0_comm_X0sq, eMul_zero_right, eAdd_zero]
        have hcY0sq : eComm w X0 (eMul w Y0 Y0) = eSmul ⟨2, by decide⟩ (eMul w Y0 Z0) := by
          unfold eComm; rw [hX0_Y0sq]
          apply Prod.ext
          · funext m; unfold eSub eAdd vSub vAdd; dsimp only
            generalize (eMul w (eMul w Y0 Y0) X0).1 m = a; generalize (eSmul ⟨2, by decide⟩ (eMul w Y0 Z0)).1 m = b
            revert a b; decide
          · unfold eSub eAdd; dsimp only
            generalize (eMul w (eMul w Y0 Y0) X0).2 = a; generalize (eSmul ⟨2, by decide⟩ (eMul w Y0 Z0)).2 = b
            revert a b; decide
        rw [hcY0sq, eMul_smul_left, eMul_smul_left]; apply congrArg (eSmul _)
        have hswap_X0sq_Z0 : eMul w Z0 (eMul w X0 X0) = eMul w (eMul w X0 X0) Z0 := by
          rw [← eMul_assoc w hcoc, ← hswap_X0Z0, eMul_assoc w hcoc, ← hswap_X0Z0, ← eMul_assoc w hcoc]
        rw [eMul_assoc w hcoc Y0, hswap_X0sq_Z0, ← eMul_assoc w hcoc Y0]
      have hC : eComm w X0 (eMul w (eMul w Y0 X0) (eMul w Z0 Z0)) = eZero := by
        have hcZ0sq : eComm w X0 (eMul w Z0 Z0) = eZero := by
          rw [eComm_mul_right w hcoc, hX0Z0, eMul_zero_left, eMul_zero_right, eAdd_zero]
        rw [eComm_mul_right w hcoc, hcZ0sq, eMul_zero_right, eAdd_zero,
            eComm_mul_right w hcoc, eComm_self, eMul_zero_right, eAdd_zero]
        have hZ0_def : eComm w X0 Y0 = Z0 := rfl
        rw [hZ0_def, ← hswap_X0Z0, eMul_assoc w hcoc X0, ← eMul_assoc w hcoc Z0, hZ0_3, eMul_zero_right]
      change eComm w X0 (eAdd (eSub (eComm w X1 Y1) (eMul w (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) Z0))
                              (eMul w (eMul w Y0 X0) (eMul w Z0 Z0))) = eZero
      rw [eComm_add_right, eComm_sub_right, hA, hB, hC, eSub_self, eAdd_zero]
    have hswap_X0Z1 : eMul w X0 Z1 = eMul w Z1 X0 := (eComm_eq_zero_iff w X0 Z1).mp hX0Z1
    -- Derived relation 5: [Y0, Z1] = 0
    have hY0Z1 : eComm w Y0 Z1 = eZero := by
      have hA : eComm w Y0 (eComm w X1 Y1) = eMul w (eMul w (eMul w (eMul w Y0 Y0) X0) Z0) Z0 := by
        rw [eComm_jacobi w hcoc, hY0Y1, eComm_zero_right, eAdd_zero,
            eComm_anticomm w X1 Y0, hX1Y0, eSmul_smul]
        have h22 : fpMul (⟨2, by decide⟩ : Fin 3) ⟨2, by decide⟩ = fpOne hp3_1 := by decide
        rw [h22, eSmul_one, eComm_mul_left w hcoc, eComm_anticomm w Y1 Z0, hY1Z0, eSmul_eZero,
            eMul_zero_right, eAdd_zero, eComm_mul_left w hcoc, hX0Y1]
        have hr1 : eMul w (eMul w (eSmul ⟨2, by decide⟩ (eMul w (eMul w Y0 Y0) Z0)) X0) Z0 =
            eSmul ⟨2, by decide⟩ (eMul w (eMul w (eMul w (eMul w Y0 Y0) X0) Z0) Z0) := by
          rw [eMul_smul_left, eMul_smul_left]; apply congrArg (eSmul _)
          rw [eMul_assoc w hcoc (eMul w Y0 Y0), ← hswap_X0Z0, ← eMul_assoc w hcoc (eMul w Y0 Y0)]
        have hr2 : eMul w (eMul w X0 (eSmul ⟨2, by decide⟩ (eMul w (eMul w Y0 Y0) Z0))) Z0 =
            eSmul ⟨2, by decide⟩ (eMul w (eMul w (eMul w X0 (eMul w Y0 Y0)) Z0) Z0) := by
          rw [eMul_smul_right, eMul_smul_left, ← eMul_assoc w hcoc X0]
        rw [eMul_add_left, hr1, hr2, hX0_Y0sq, eMul_add_left, eMul_add_left, eMul_smul_left, eMul_smul_left]
        have hZ3term : eMul w (eMul w (eMul w Y0 Z0) Z0) Z0 = eZero := by
          rw [eMul_assoc w hcoc Y0, eMul_assoc w hcoc Y0, hZ0_3, eMul_zero_right]
        rw [hZ3term, eSmul_eZero, eAdd_zero]
        apply Prod.ext
        · funext m; unfold eAdd eSmul vAdd vSmul; dsimp only
          generalize (eMul w (eMul w (eMul w (eMul w Y0 Y0) X0) Z0) Z0).1 m = a; revert a; decide
        · unfold eAdd eSmul; dsimp only
          generalize (eMul w (eMul w (eMul w (eMul w Y0 Y0) X0) Z0) Z0).2 = a; revert a; decide
      have hB : eComm w Y0 (eMul w (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) Z0) =
          eMul w (eMul w (eMul w (eMul w Y0 Y0) X0) Z0) Z0 := by
        rw [eComm_mul_right w hcoc, hY0Z0, eMul_zero_right, eAdd_zero,
            eComm_mul_right w hcoc, hY0_comm_Y0sq, eMul_zero_left, eZero_add]
        have hcX0sq : eComm w Y0 (eMul w X0 X0) = eMul w X0 Z0 := by
          rw [eComm_anticomm w (eMul w X0 X0) Y0]
          have h1 : eComm w (eMul w X0 X0) Y0 = eSmul ⟨2, by decide⟩ (eMul w X0 Z0) := by
            unfold eComm; rw [hX0sq_Y0]
            apply Prod.ext
            · funext m; unfold eSub eAdd vSub vAdd; dsimp only
              generalize (eMul w Y0 (eMul w X0 X0)).1 m = a; generalize (eSmul ⟨2, by decide⟩ (eMul w X0 Z0)).1 m = b
              revert a b; decide
            · unfold eSub eAdd; dsimp only
              generalize (eMul w Y0 (eMul w X0 X0)).2 = a; generalize (eSmul ⟨2, by decide⟩ (eMul w X0 Z0)).2 = b
              revert a b; decide
          rw [h1, eSmul_smul]
          have h22 : fpMul (⟨2, by decide⟩ : Fin 3) ⟨2, by decide⟩ = fpOne hp3_1 := by decide
          rw [h22, eSmul_one]
        rw [hcX0sq, ← eMul_assoc w hcoc (eMul w Y0 Y0)]
      have hC : eComm w Y0 (eMul w (eMul w Y0 X0) (eMul w Z0 Z0)) = eZero := by
        have hcZ0sq : eComm w Y0 (eMul w Z0 Z0) = eZero := by
          rw [eComm_mul_right w hcoc, hY0Z0, eMul_zero_left, eMul_zero_right, eAdd_zero]
        rw [eComm_mul_right w hcoc, hcZ0sq, eMul_zero_right, eAdd_zero,
            eComm_mul_right w hcoc, eComm_self, eMul_zero_left, eZero_add,
            eComm_anticomm w X0 Y0]
        change eMul w (eMul w Y0 (eSmul ⟨2, by decide⟩ Z0)) (eMul w Z0 Z0) = eZero
        rw [eMul_smul_right, eMul_smul_left, eMul_assoc w hcoc Y0, ← eMul_assoc w hcoc Z0, hZ0_3, eMul_zero_right, eSmul_eZero]
      change eComm w Y0 (eAdd (eSub (eComm w X1 Y1) (eMul w (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) Z0))
                              (eMul w (eMul w Y0 X0) (eMul w Z0 Z0))) = eZero
      rw [eComm_add_right, eComm_sub_right, hA, hB, hC, eSub_self, eAdd_zero]
    have hswap_Y0Z1 : eMul w Y0 Z1 = eMul w Z1 Y0 := (eComm_eq_zero_iff w Y0 Z1).mp hY0Z1
    -- Derived relation 6: [Z0, Z1] = 0
    have hZ0Z1 : eComm w Z0 Z1 = eZero := by
      rw [eComm_anticomm w Z1 Z0]
      have h1 : eComm w Z1 Z0 = eZero := by
        change eComm w Z1 (eComm w X0 Y0) = eZero
        rw [eComm_jacobi w hcoc, eComm_anticomm w X0 Z1, hX0Z1, eSmul_eZero, eComm_zero_left, eZero_add,
            eComm_anticomm w Y0 Z1, hY0Z1, eSmul_eZero, eComm_zero_right]
      rw [h1, eSmul_eZero]
    have hswap_Z0Z1 : eMul w Z0 Z1 = eMul w Z1 Z0 := (eComm_eq_zero_iff w Z0 Z1).mp hZ0Z1
    -- Helper for commuting a central element past ePow3
    have hcomm_pow : ∀ a b : E3, eMul w a b = eMul w b a → ∀ k : Fin 3, eMul w a (ePow3 w b k) = eMul w (ePow3 w b k) a := by
      intro a b hab k
      match k with
      | ⟨0, _⟩ => exact (eMul_one_right w hcoc.1 a).trans (eMul_one_left w hcoc.1 a).symm
      | ⟨1, _⟩ => exact hab
      | ⟨2, _⟩ => calc eMul w a (eMul w b b) = eMul w (eMul w a b) b := (eMul_assoc w hcoc _ _ _).symm
                    _ = eMul w (eMul w b a) b := by rw [hab]
                    _ = eMul w b (eMul w a b) := eMul_assoc w hcoc _ _ _
                    _ = eMul w b (eMul w b a) := by rw [hab]
                    _ = eMul w (eMul w b b) a := (eMul_assoc w hcoc _ _ _).symm
    have hPBW_eq : ∀ j0 j1 i0 i1 k0 k1 : Fin 3, ePBW w j0 j1 i0 i1 k0 k1 =
        eMul w (eMul w (eMul w (ePow3 w Y0 j0) (ePow3 w Y1 j1)) (eMul w (ePow3 w X0 i0) (ePow3 w X1 i1)))
               (eMul w (ePow3 w Z0 k0) (ePow3 w Z1 k1)) := fun _ _ _ _ _ _ => rfl
    have hPow0 : ∀ x, ePow3 w x ⟨0, by decide⟩ = eOne := fun _ => rfl
    have hPow1 : ∀ x, ePow3 w x ⟨1, by decide⟩ = x := fun _ => rfl
    have hPow2 : ∀ x, ePow3 w x ⟨2, by decide⟩ = eMul w x x := fun _ => rfl
    have hPBW_Y0_1 : ∀ j1 i0 i1 k0 k1,
        ePBW w ⟨1, by decide⟩ j1 i0 i1 k0 k1 = eMul w Y0 (ePBW w ⟨0, by decide⟩ j1 i0 i1 k0 k1) := by
      intro j1 i0 i1 k0 k1
      rw [hPBW_eq, hPBW_eq, hPow1, hPow0, eMul_one_left w hcoc.1, ← eMul_assoc w hcoc Y0, ← eMul_assoc w hcoc Y0]
    have hPBW_Y0_2 : ∀ j1 i0 i1 k0 k1,
        ePBW w ⟨2, by decide⟩ j1 i0 i1 k0 k1 = eMul w Y0 (ePBW w ⟨1, by decide⟩ j1 i0 i1 k0 k1) := by
      intro j1 i0 i1 k0 k1
      rw [hPBW_eq, hPBW_eq, hPow2, hPow1, ← eMul_assoc w hcoc Y0, ← eMul_assoc w hcoc Y0, ← eMul_assoc w hcoc Y0]
    have hPBW_Y1_1 : ∀ i0 i1 k0 k1,
        ePBW w ⟨0, by decide⟩ ⟨1, by decide⟩ i0 i1 k0 k1 = eMul w Y1 (ePBW w ⟨0, by decide⟩ ⟨0, by decide⟩ i0 i1 k0 k1) := by
      intro i0 i1 k0 k1
      rw [hPBW_eq, hPBW_eq, hPow0, hPow1, hPow0, eMul_one_left w hcoc.1, eMul_one_left w hcoc.1, eMul_one_left w hcoc.1,
          eMul_assoc w hcoc Y1]
    have hPBW_Y1_2 : ∀ i0 i1 k0 k1,
        ePBW w ⟨0, by decide⟩ ⟨2, by decide⟩ i0 i1 k0 k1 = eMul w Y1 (ePBW w ⟨0, by decide⟩ ⟨1, by decide⟩ i0 i1 k0 k1) := by
      intro i0 i1 k0 k1
      rw [hPBW_eq, hPBW_eq, hPow0, hPow2, hPow1, eMul_one_left w hcoc.1, eMul_one_left w hcoc.1,
          ← eMul_assoc w hcoc Y1, ← eMul_assoc w hcoc Y1]
    -- Step 1: Z0 and Z1 preserve InSpanS
    have hS_Z0 : ∀ x, InSpanS w x → InSpanS w (eMul w Z0 x) := by
      apply inSpanS_mul_left_of_pbw; intro j0 j1 i0 i1 k0 k1
      have hmove : eMul w Z0 (ePBW w j0 j1 i0 i1 k0 k1) =
          eMul w (eMul w (eMul w (ePow3 w Y0 j0) (ePow3 w Y1 j1)) (eMul w (ePow3 w X0 i0) (ePow3 w X1 i1)))
              (eMul w (eMul w Z0 (ePow3 w Z0 k0)) (ePow3 w Z1 k1)) := by
        rw [hPBW_eq]
        rw [← eMul_assoc w hcoc Z0, ← eMul_assoc w hcoc Z0, ← eMul_assoc w hcoc Z0,
            hcomm_pow Z0 Y0 hswap_Y0Z0.symm j0, eMul_assoc w hcoc (ePow3 w Y0 j0),
            hcomm_pow Z0 Y1 hswap_Y1Z0.symm j1, ← eMul_assoc w hcoc (ePow3 w Y0 j0),
            eMul_assoc w hcoc (eMul w (ePow3 w Y0 j0) (ePow3 w Y1 j1)),
            ← eMul_assoc w hcoc Z0, hcomm_pow Z0 X0 hswap_X0Z0.symm i0,
            eMul_assoc w hcoc (ePow3 w X0 i0), hcomm_pow Z0 X1 hswap_X1Z0.symm i1,
            ← eMul_assoc w hcoc (ePow3 w X0 i0), ← eMul_assoc w hcoc (eMul w (ePow3 w Y0 j0) (ePow3 w Y1 j1)),
            eMul_assoc w hcoc (eMul w (eMul w (ePow3 w Y0 j0) (ePow3 w Y1 j1)) (eMul w (ePow3 w X0 i0) (ePow3 w X1 i1))),
            ← eMul_assoc w hcoc Z0]
      rw [hmove]; clear hmove
      cases k0 with | mk kv hkv =>
      match kv, hkv with
      | 0, _ => rw [hPow0, eMul_one_right w hcoc.1, ← hPow1 Z0, ← hPBW_eq]; exact inSpanS_ePBW w j0 j1 i0 i1 ⟨1, by decide⟩ k1
      | 1, _ => rw [hPow1, ← hPow2 Z0, ← hPBW_eq]; exact inSpanS_ePBW w j0 j1 i0 i1 ⟨2, by decide⟩ k1
      | 2, _ => rw [hPow2, ← eMul_assoc w hcoc Z0, hZ0_3, eMul_zero_left, eMul_zero_right]; exact inSpanS_eZero w
    have hS_Z1 : ∀ x, InSpanS w x → InSpanS w (eMul w Z1 x) := by
      apply inSpanS_mul_left_of_pbw; intro j0 j1 i0 i1 k0 k1
      have hmove : eMul w Z1 (ePBW w j0 j1 i0 i1 k0 k1) =
          eMul w (eMul w (eMul w (ePow3 w Y0 j0) (ePow3 w Y1 j1)) (eMul w (ePow3 w X0 i0) (ePow3 w X1 i1)))
              (eMul w (ePow3 w Z0 k0) (eMul w Z1 (ePow3 w Z1 k1))) := by
        rw [hPBW_eq]
        rw [← eMul_assoc w hcoc Z1, ← eMul_assoc w hcoc Z1, ← eMul_assoc w hcoc Z1,
            hcomm_pow Z1 Y0 hswap_Y0Z1.symm j0, eMul_assoc w hcoc (ePow3 w Y0 j0),
            hcomm_pow Z1 Y1 hswap_Y1Z1.symm j1, ← eMul_assoc w hcoc (ePow3 w Y0 j0),
            eMul_assoc w hcoc (eMul w (ePow3 w Y0 j0) (ePow3 w Y1 j1)),
            ← eMul_assoc w hcoc Z1, hcomm_pow Z1 X0 hswap_X0Z1.symm i0,
            eMul_assoc w hcoc (ePow3 w X0 i0), hcomm_pow Z1 X1 hswap_X1Z1.symm i1,
            ← eMul_assoc w hcoc (ePow3 w X0 i0), ← eMul_assoc w hcoc (eMul w (ePow3 w Y0 j0) (ePow3 w Y1 j1)),
            eMul_assoc w hcoc (eMul w (eMul w (ePow3 w Y0 j0) (ePow3 w Y1 j1)) (eMul w (ePow3 w X0 i0) (ePow3 w X1 i1))),
            ← eMul_assoc w hcoc Z1, hcomm_pow Z1 Z0 hswap_Z0Z1.symm k0, eMul_assoc w hcoc (ePow3 w Z0 k0)]
      rw [hmove]; clear hmove
      cases k1 with | mk kv hkv =>
      match kv, hkv with
      | 0, _ => rw [hPow0, eMul_one_right w hcoc.1, ← hPow1 Z1, ← hPBW_eq]; exact inSpanS_ePBW w j0 j1 i0 i1 k0 ⟨1, by decide⟩
      | 1, _ => rw [hPow1, ← hPow2 Z1, ← hPBW_eq]; exact inSpanS_ePBW w j0 j1 i0 i1 k0 ⟨2, by decide⟩
      | 2, _ => rw [hPow2, ← eMul_assoc w hcoc Z1, hZ1_3, eMul_zero_right, eMul_zero_right]; exact inSpanS_eZero w
    -- Step 2: Y0 and Y1 preserve InSpanS
    have hS_Y0 : ∀ x, InSpanS w x → InSpanS w (eMul w Y0 x) := by
      apply inSpanS_mul_left_of_pbw; intro j0 j1 i0 i1 k0 k1
      rw [hPBW_eq, ← eMul_assoc w hcoc Y0, ← eMul_assoc w hcoc Y0, ← eMul_assoc w hcoc Y0]
      cases j0 with | mk jv hjv =>
      match jv, hjv with
      | 0, _ => rw [hPow0, eMul_one_right w hcoc.1, ← hPow1 Y0, ← hPBW_eq]; exact inSpanS_ePBW w ⟨1, by decide⟩ j1 i0 i1 k0 k1
      | 1, _ => rw [hPow1, ← hPow2 Y0, ← hPBW_eq]; exact inSpanS_ePBW w ⟨2, by decide⟩ j1 i0 i1 k0 k1
      | 2, _ => rw [hPow2, ← eMul_assoc w hcoc Y0, hY0_3, eMul_zero_left, eMul_zero_left, eMul_zero_left]; exact inSpanS_eZero w
    have hS_Y1 : ∀ x, InSpanS w x → InSpanS w (eMul w Y1 x) := by
      apply inSpanS_mul_left_of_pbw; intro j0 j1 i0 i1 k0 k1
      rw [hPBW_eq, ← eMul_assoc w hcoc Y1, ← eMul_assoc w hcoc Y1, ← eMul_assoc w hcoc Y1,
          hcomm_pow Y1 Y0 hswap_Y0Y1.symm j0, eMul_assoc w hcoc (ePow3 w Y0 j0)]
      cases j1 with | mk jv hjv =>
      match jv, hjv with
      | 0, _ => rw [hPow0, eMul_one_right w hcoc.1, ← hPow1 Y1, ← hPBW_eq]; exact inSpanS_ePBW w j0 ⟨1, by decide⟩ i0 i1 k0 k1
      | 1, _ => rw [hPow1, ← hPow2 Y1, ← hPBW_eq]; exact inSpanS_ePBW w j0 ⟨2, by decide⟩ i0 i1 k0 k1
      | 2, _ => rw [hPow2, ← eMul_assoc w hcoc Y1, hY1_3, eMul_zero_right, eMul_zero_left, eMul_zero_left]; exact inSpanS_eZero w
    -- Step 3: X0 preserves InSpanS
    have hX0Y1_eq : eMul w X0 Y1 = eAdd (eMul w Y1 X0) (eSmul ⟨2, by decide⟩ (eMul w (eMul w Y0 Y0) Z0)) := by
      have h : eSub (eMul w X0 Y1) (eMul w Y1 X0) = eSmul ⟨2, by decide⟩ (eMul w (eMul w Y0 Y0) Z0) := hX0Y1
      rw [← h]; apply Prod.ext
      · funext m; unfold eAdd eSub vAdd vSub; dsimp only
        generalize (eMul w X0 Y1).1 m = a; generalize (eMul w Y1 X0).1 m = b; revert a b; decide
      · unfold eAdd eSub; dsimp only
        generalize (eMul w X0 Y1).2 = a; generalize (eMul w Y1 X0).2 = b; revert a b; decide
    have hS_X0 : ∀ x, InSpanS w x → InSpanS w (eMul w X0 x) := by
      apply inSpanS_mul_left_of_pbw
      have hbase : ∀ i0 i1 k0 k1 : Fin 3,
          InSpanS w (eMul w X0 (ePBW w ⟨0, by decide⟩ ⟨0, by decide⟩ i0 i1 k0 k1)) := by
        intro i0 i1 k0 k1
        have hY01_one : eMul w (ePow3 w Y0 ⟨0, by decide⟩) (ePow3 w Y1 ⟨0, by decide⟩) = eOne :=
          eMul_one_left w hcoc.1 eOne
        have heq : eMul w X0 (ePBW w ⟨0, by decide⟩ ⟨0, by decide⟩ i0 i1 k0 k1) =
            eMul w (eMul w (eMul w (ePow3 w Y0 ⟨0, by decide⟩) (ePow3 w Y1 ⟨0, by decide⟩)) (eMul w (eMul w X0 (ePow3 w X0 i0)) (ePow3 w X1 i1)))
                (eMul w (ePow3 w Z0 k0) (ePow3 w Z1 k1)) := by
          rw [hPBW_eq, hY01_one, eMul_one_left w hcoc.1, eMul_one_left w hcoc.1,
              ← eMul_assoc w hcoc X0, ← eMul_assoc w hcoc X0]
        rw [heq]; clear heq hY01_one
        cases i0 with | mk iv hiv =>
        match iv, hiv with
        | 0, _ => rw [hPow0 X0, eMul_one_right w hcoc.1, ← hPow1 X0, ← hPBW_eq]; exact inSpanS_ePBW w ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ i1 k0 k1
        | 1, _ => rw [hPow1, ← hPow2 X0, ← hPBW_eq]; exact inSpanS_ePBW w ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ i1 k0 k1
        | 2, _ => rw [hPow2, ← eMul_assoc w hcoc X0, hX0_3, eMul_zero_left, eMul_zero_right, eMul_zero_left]; exact inSpanS_eZero w
      have hstepY1 : ∀ j1 i0 i1 k0 k1 : Fin 3,
          InSpanS w (eMul w X0 (ePBW w ⟨0, by decide⟩ j1 i0 i1 k0 k1)) := by
        intro j1 i0 i1 k0 k1
        have hstep : ∀ y, InSpanS w y → InSpanS w (eMul w X0 y) → InSpanS w (eMul w X0 (eMul w Y1 y)) := by
          intro y hy hXy
          rw [← eMul_assoc w hcoc, hX0Y1_eq, eMul_add_left, eMul_assoc w hcoc, eMul_smul_left,
              eMul_assoc w hcoc, eMul_assoc w hcoc]
          exact inSpanS_add (hS_Y1 _ hXy) (inSpanS_smul _ (hS_Y0 _ (hS_Y0 _ (hS_Z0 _ hy))))
        cases j1 with | mk jv hjv =>
        match jv, hjv with
        | 0, _ => exact hbase i0 i1 k0 k1
        | 1, _ => rw [hPBW_Y1_1]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (hbase i0 i1 k0 k1)
        | 2, _ => rw [hPBW_Y1_2]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (by rw [hPBW_Y1_1]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (hbase i0 i1 k0 k1))
      intro j0 j1 i0 i1 k0 k1
      have hstep : ∀ y, InSpanS w y → InSpanS w (eMul w X0 y) → InSpanS w (eMul w X0 (eMul w Y0 y)) := by
        intro y hy hXy
        rw [← eMul_assoc w hcoc, hX0Y0_eq, eMul_add_left, eMul_assoc w hcoc]
        exact inSpanS_add (hS_Y0 _ hXy) (hS_Z0 _ hy)
      cases j0 with | mk jv hjv =>
      match jv, hjv with
      | 0, _ => exact hstepY1 j1 i0 i1 k0 k1
      | 1, _ => rw [hPBW_Y0_1]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (hstepY1 j1 i0 i1 k0 k1)
      | 2, _ => rw [hPBW_Y0_2]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (by rw [hPBW_Y0_1]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (hstepY1 j1 i0 i1 k0 k1))
    -- Step 4: X1 preserves InSpanS
    have hX1Y0_eq : eMul w X1 Y0 = eAdd (eMul w Y0 X1) (eSmul ⟨2, by decide⟩ (eMul w (eMul w X0 X0) Z0)) := by
      have h : eSub (eMul w X1 Y0) (eMul w Y0 X1) = eSmul ⟨2, by decide⟩ (eMul w (eMul w X0 X0) Z0) := hX1Y0
      rw [← h]; apply Prod.ext
      · funext m; unfold eAdd eSub vAdd vSub; dsimp only
        generalize (eMul w X1 Y0).1 m = a; generalize (eMul w Y0 X1).1 m = b; revert a b; decide
      · unfold eAdd eSub; dsimp only
        generalize (eMul w X1 Y0).2 = a; generalize (eMul w Y0 X1).2 = b; revert a b; decide
    have hX1Y1_eq : eMul w X1 Y1 =
        eAdd (eMul w Y1 X1) (eSub (eAdd Z1 (eMul w (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) Z0)) (eMul w (eMul w Y0 X0) (eMul w Z0 Z0))) := by
      have h : eAdd (eSub (eSub (eMul w X1 Y1) (eMul w Y1 X1)) (eMul w (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) Z0))
                    (eMul w (eMul w Y0 X0) (eMul w Z0 Z0)) = Z1 := rfl
      rw [← h]; apply Prod.ext
      · funext m; unfold eAdd eSub vAdd vSub; dsimp only
        generalize (eMul w X1 Y1).1 m = a; generalize (eMul w Y1 X1).1 m = b
        generalize (eMul w (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) Z0).1 m = c
        generalize (eMul w (eMul w Y0 X0) (eMul w Z0 Z0)).1 m = d
        revert a b c d; decide
      · unfold eAdd eSub; dsimp only
        generalize (eMul w X1 Y1).2 = a; generalize (eMul w Y1 X1).2 = b
        generalize (eMul w (eMul w (eMul w Y0 Y0) (eMul w X0 X0)) Z0).2 = c
        generalize (eMul w (eMul w Y0 X0) (eMul w Z0 Z0)).2 = d
        revert a b c d; decide
    have hS_X1 : ∀ x, InSpanS w x → InSpanS w (eMul w X1 x) := by
      apply inSpanS_mul_left_of_pbw
      have hbase : ∀ i0 i1 k0 k1 : Fin 3,
          InSpanS w (eMul w X1 (ePBW w ⟨0, by decide⟩ ⟨0, by decide⟩ i0 i1 k0 k1)) := by
        intro i0 i1 k0 k1
        have hY01_one : eMul w (ePow3 w Y0 ⟨0, by decide⟩) (ePow3 w Y1 ⟨0, by decide⟩) = eOne :=
          eMul_one_left w hcoc.1 eOne
        have heq : eMul w X1 (ePBW w ⟨0, by decide⟩ ⟨0, by decide⟩ i0 i1 k0 k1) =
            eMul w (eMul w (eMul w (ePow3 w Y0 ⟨0, by decide⟩) (ePow3 w Y1 ⟨0, by decide⟩)) (eMul w (ePow3 w X0 i0) (eMul w X1 (ePow3 w X1 i1))))
                (eMul w (ePow3 w Z0 k0) (ePow3 w Z1 k1)) := by
          rw [hPBW_eq, hY01_one, eMul_one_left w hcoc.1, eMul_one_left w hcoc.1,
              ← eMul_assoc w hcoc X1, ← eMul_assoc w hcoc X1,
              hcomm_pow X1 X0 hswap_X0X1.symm i0, eMul_assoc w hcoc (ePow3 w X0 i0)]
        rw [heq]; clear heq hY01_one
        cases i1 with | mk iv hiv =>
        match iv, hiv with
        | 0, _ => rw [hPow0 X1, eMul_one_right w hcoc.1, ← hPow1 X1, ← hPBW_eq]; exact inSpanS_ePBW w ⟨0, by decide⟩ ⟨0, by decide⟩ i0 ⟨1, by decide⟩ k0 k1
        | 1, _ => rw [hPow1, ← hPow2 X1, ← hPBW_eq]; exact inSpanS_ePBW w ⟨0, by decide⟩ ⟨0, by decide⟩ i0 ⟨2, by decide⟩ k0 k1
        | 2, _ => rw [hPow2, ← eMul_assoc w hcoc X1, hX1_3, eMul_zero_right, eMul_zero_right, eMul_zero_left]; exact inSpanS_eZero w
      have hstepY1 : ∀ j1 i0 i1 k0 k1 : Fin 3,
          InSpanS w (eMul w X1 (ePBW w ⟨0, by decide⟩ j1 i0 i1 k0 k1)) := by
        intro j1 i0 i1 k0 k1
        have hstep : ∀ y, InSpanS w y → InSpanS w (eMul w X1 y) → InSpanS w (eMul w X1 (eMul w Y1 y)) := by
          intro y hy hX1y
          rw [← eMul_assoc w hcoc, hX1Y1_eq, eMul_add_left, eMul_sub_left, eMul_add_left, eMul_assoc w hcoc]
          apply inSpanS_add (hS_Y1 _ hX1y)
          apply inSpanS_sub
          · apply inSpanS_add (hS_Z1 _ hy)
            rw [eMul_assoc w hcoc, eMul_assoc w hcoc, eMul_assoc w hcoc, eMul_assoc w hcoc]
            exact hS_Y0 _ (hS_Y0 _ (hS_X0 _ (hS_X0 _ (hS_Z0 _ hy))))
          · rw [eMul_assoc w hcoc, eMul_assoc w hcoc, eMul_assoc w hcoc]
            exact hS_Y0 _ (hS_X0 _ (hS_Z0 _ (hS_Z0 _ hy)))
        cases j1 with | mk jv hjv =>
        match jv, hjv with
        | 0, _ => exact hbase i0 i1 k0 k1
        | 1, _ => rw [hPBW_Y1_1]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (hbase i0 i1 k0 k1)
        | 2, _ => rw [hPBW_Y1_2]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (by rw [hPBW_Y1_1]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (hbase i0 i1 k0 k1))
      intro j0 j1 i0 i1 k0 k1
      have hstep : ∀ y, InSpanS w y → InSpanS w (eMul w X1 y) → InSpanS w (eMul w X1 (eMul w Y0 y)) := by
        intro y hy hX1y
        rw [← eMul_assoc w hcoc, hX1Y0_eq, eMul_add_left, eMul_assoc w hcoc, eMul_smul_left,
            eMul_assoc w hcoc, eMul_assoc w hcoc]
        exact inSpanS_add (hS_Y0 _ hX1y) (inSpanS_smul _ (hS_X0 _ (hS_X0 _ (hS_Z0 _ hy))))
      cases j0 with | mk jv hjv =>
      match jv, hjv with
      | 0, _ => exact hstepY1 j1 i0 i1 k0 k1
      | 1, _ => rw [hPBW_Y0_1]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (hstepY1 j1 i0 i1 k0 k1)
      | 2, _ => rw [hPBW_Y0_2]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (by rw [hPBW_Y0_1]; exact hstep _ (inSpanS_ePBW w _ _ _ _ _ _) (hstepY1 j1 i0 i1 k0 k1))
    -- Step 5: Every eBasis w a preserves InSpanS by left multiplication!
    have hS_pow : ∀ g : E3, (∀ y, InSpanS w y → InSpanS w (eMul w g y)) →
        ∀ k : Fin 3, ∀ y, InSpanS w y → InSpanS w (eMul w (ePow3 w g k) y) := by
      intro g hg k y hy
      match k with
      | ⟨0, _⟩ => rw [ePow3, eMul_one_left w hcoc.1]; exact hy
      | ⟨1, _⟩ => exact hg y hy
      | ⟨2, _⟩ => rw [ePow3, eMul_assoc w hcoc]; exact hg _ (hg y hy)
    have hS_eBasis_mul : ∀ a b : Fin B3.dim, InSpanS w (eMul w (eBasis w a) (eBasis w b)) := by
      intro a b
      unfold eBasis; dsimp only
      rw [eMul_smul_left]; apply inSpanS_smul
      rw [hPBW_eq]
      rw [eMul_assoc w hcoc, eMul_assoc w hcoc, eMul_assoc w hcoc, eMul_assoc w hcoc, eMul_assoc w hcoc]
      exact hS_pow Y0 hS_Y0 _ _ (hS_pow Y1 hS_Y1 _ _ (hS_pow X0 hS_X0 _ _
        (hS_pow X1 hS_X1 _ _ (hS_pow Z0 hS_Z0 _ _ (hS_pow Z1 hS_Z1 _ _ (inSpanS_eBasis w b))))))
    -- Step 6: Extract v(m) = (eBasis w m).2 and verify cobarD1 B3 v = w!
    let v : Fin B3.dim → Fin 3 := fun m => (eBasis w m).2
    have hEps : HasStdEps hp3_1 B3 := heisenbergCoalg_hasStdEps hp3_1 h9_0
    have hB3 : IsCoalg hp3_1 B3 := heisenbergCoalg_isCoalg hp3_1 h9_0 (isPPowerLike_sq isOddPrime_3)
    refine ⟨v, (inAug_std_iff hEps v).mpr (eBasis_unit_snd w hcoc.1), fun a b => ?_⟩
    by_cases hab : a = B3.unitIdx ∨ b = B3.unitIdx
    · have hw0 : w a b = fpZero hp3_0 := by
        have haug := (inAug2_std_iff hEps w).mp hcoc.1
        rcases hab with rfl | rfl
        · exact haug.1 b
        · exact haug.2 a
      rw [hw0]; unfold cobarD1
      apply fpSum_eq_zero; intro m
      rw [redDelta_std hB3 hEps, if_pos hab, fpMul_zero]
    · have ha : a ≠ B3.unitIdx := fun h => hab (Or.inl h)
      have hb : b ≠ B3.unitIdx := fun h => hab (Or.inr h)
      have hsnd := inSpanS_snd_eq (hS_eBasis_mul a b)
      have hfst : ∀ m, (eMul w (eBasis w a) (eBasis w b)).1 m = B3.delta m a b := by
        intro m; unfold eMul; dsimp only; rw [eBasis_fst, eBasis_fst, vMul_eIdx]
      have hlhs : (eMul w (eBasis w a) (eBasis w b)).2 = w a b := by
        unfold eMul wPair; dsimp only
        rw [eBasis_fst, eBasis_fst]
        unfold eIdx
        rw [if_neg ha.symm, if_neg hb.symm, fpMul_zero, fpZero_mul, fpAdd_zero, fpZero_add]
        rw [fpSum_single hp3_0 a]
        · rw [fpSum_single hp3_0 b]
          · simp only [↓reduceIte, fpMul_one, fpOne_mul]
          · intro b' hb'; simp only [if_neg hb', fpMul_zero, fpZero_mul]
        · intro a' ha'; apply fpSum_eq_zero; intro b'; simp only [if_neg ha', fpZero_mul]
      rw [hlhs] at hsnd
      rw [hsnd]; unfold cobarD1
      apply fpSum_congr; intro m
      rw [hfst m, redDelta_std hB3 hEps, if_neg hab, fpMul_comm]

/-! ## Part 4: Non-Isomorphism `B*(3) ≇ H*(3) ⊗ H*(3)` and Main Theorem Assembly -/

private abbrev hH3pos : 0 < (HStar 3 isOddPrime_3).dim :=
  Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (by decide)

private abbrev D3 : RawCoalg 3 :=
  coalgTensor (HStar 3 isOddPrime_3) (HStar 3 isOddPrime_3) hH3pos

private def degH3 (idx : Fin (HStar 3 isOddPrime_3).dim) : Nat :=
  (monI idx).val + (monJ hp3_0 idx).val + 2 * (monK hp3_0 idx).val

private def degD3 (m : Fin D3.dim) : Nat :=
  degH3 (pairFst m) + degH3 (pairSnd hH3pos m)

private theorem degH3_zero_iff (idx : Fin (HStar 3 isOddPrime_3).dim) :
    degH3 idx = 0 ↔ idx = (HStar 3 isOddPrime_3).unitIdx := by
  unfold degH3 HStar heisenbergCoalg; dsimp only
  constructor
  · intro h
    rw [← monIdx_eta hp3_0 idx]
    congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
  · intro h
    rw [h, monI_monIdx, monJ_monIdx, monK_monIdx]; rfl

private theorem degD3_zero_iff (m : Fin D3.dim) :
    degD3 m = 0 ↔ m = D3.unitIdx := by
  unfold degD3 D3 coalgTensor; dsimp only
  constructor
  · intro h
    have h1 : pairFst m = (HStar 3 isOddPrime_3).unitIdx := (degH3_zero_iff _).mp (by omega)
    have h2 : pairSnd hH3pos m = (HStar 3 isOddPrime_3).unitIdx := (degH3_zero_iff _).mp (by omega)
    rw [← pairIdx_eta hH3pos m, h1, h2]
  · intro h
    rw [h, pairFst_pairIdx, pairSnd_pairIdx, (degH3_zero_iff _).mpr rfl]

private theorem H3_delta_preserves_deg (m a b : Fin (HStar 3 isOddPrime_3).dim)
    (hne : (HStar 3 isOddPrime_3).delta m a b ≠ fpZero hp3_0) :
    degH3 m = degH3 a + degH3 b := by
  unfold HStar heisenbergCoalg heisDeltaCoeff at hne; dsimp only at hne
  by_cases hlc : (monK hp3_0 a).val + (monK hp3_0 b).val ≤ (monK hp3_0 m).val
  · rw [if_pos hlc] at hne
    by_cases hcond : (monK hp3_0 m).val - (monK hp3_0 a).val - (monK hp3_0 b).val ≤ (monI a).val ∧
        (monK hp3_0 m).val - (monK hp3_0 a).val - (monK hp3_0 b).val ≤ (monJ hp3_0 b).val ∧
        (monI a).val - ((monK hp3_0 m).val - (monK hp3_0 a).val - (monK hp3_0 b).val) + (monI b).val = (monI m).val ∧
        (monJ hp3_0 a).val + ((monJ hp3_0 b).val - ((monK hp3_0 m).val - (monK hp3_0 a).val - (monK hp3_0 b).val)) = (monJ hp3_0 m).val
    · unfold degH3; omega
    · rw [if_neg hcond] at hne; exact absurd rfl hne
  · rw [if_neg hlc] at hne; exact absurd rfl hne

private theorem D3_delta_preserves_deg (m a b : Fin D3.dim)
    (hne : D3.delta m a b ≠ fpZero hp3_0) :
    degD3 m = degD3 a + degD3 b := by
  unfold D3 coalgTensor at hne; dsimp only at hne
  have h1 : (HStar 3 isOddPrime_3).delta (pairFst m) (pairFst a) (pairFst b) ≠ fpZero hp3_0 := by
    intro h0; rw [h0, fpZero_mul] at hne; exact hne rfl
  have h2 : (HStar 3 isOddPrime_3).delta (pairSnd hH3pos m) (pairSnd hH3pos a) (pairSnd hH3pos b) ≠ fpZero hp3_0 := by
    intro h0; rw [h0, fpMul_zero] at hne; exact hne rfl
  unfold degD3
  rw [H3_delta_preserves_deg _ _ _ h1, H3_delta_preserves_deg _ _ _ h2]
  omega

private theorem exists_max_fin {n : Nat} (val : Fin n → Nat) (P : Fin n → Prop) [DecidablePred P]
    (hex : ∃ i, P i) : ∃ i0, P i0 ∧ ∀ i, P i → val i ≤ val i0 := by
  induction n with
  | zero => obtain ⟨i, _⟩ := hex; exact Fin.elim0 i
  | succ k ih =>
    by_cases htail : ∃ i : Fin k, P i.succ
    · obtain ⟨j0, hj0P, hj0max⟩ := ih (fun i => val i.succ) (fun i => P i.succ) htail
      by_cases h0 : P ⟨0, Nat.zero_lt_succ k⟩
      · by_cases hle : val ⟨0, Nat.zero_lt_succ k⟩ ≤ val j0.succ
        · refine ⟨j0.succ, hj0P, fun i hi => ?_⟩
          cases i using Fin.cases with
          | zero => exact hle
          | succ r => exact hj0max r hi
        · refine ⟨⟨0, Nat.zero_lt_succ k⟩, h0, fun i hi => ?_⟩
          cases i using Fin.cases with
          | zero => exact Nat.le_refl _
          | succ r => have := hj0max r hi; omega
      · refine ⟨j0.succ, hj0P, fun i hi => ?_⟩
        cases i using Fin.cases with
        | zero => exact absurd hi h0
        | succ r => exact hj0max r hi
    · obtain ⟨i, hi⟩ := hex
      cases i using Fin.cases with
      | zero =>
        refine ⟨⟨0, Nat.zero_lt_succ k⟩, hi, fun j hj => ?_⟩
        cases j using Fin.cases with
        | zero => exact Nat.le_refl _
        | succ r => exact absurd ⟨r, hj⟩ htail
      | succ r => exact absurd ⟨r, hi⟩ htail

private theorem coalgIso_B3_D3_preserves_unit (f : CoalgIso hp3_1 B3 D3) :
    (∀ n, f.toMat B3.unitIdx n = if n = D3.unitIdx then fpOne hp3_1 else fpZero hp3_0) ∧
    (∀ m, f.invMat D3.unitIdx m = if m = B3.unitIdx then fpOne hp3_1 else fpZero hp3_0) := by
  have hB3 : IsCoalg hp3_1 B3 := heisenbergCoalg_isCoalg hp3_1 h9_0 (isPPowerLike_sq isOddPrime_3)
  have hB3eps : HasStdEps hp3_1 B3 := heisenbergCoalg_hasStdEps hp3_1 h9_0
  have hD3eps : HasStdEps hp3_1 D3 :=
    coalgTensor_hasStdEps (heisenbergCoalg_hasStdEps hp3_1 hp3_0) (heisenbergCoalg_hasStdEps hp3_1 hp3_0)
  let g : Fin D3.dim → Fin 3 := fun n => f.toMat B3.unitIdx n
  have hg_eps : g D3.unitIdx = fpOne hp3_1 := by
    have hm := f.map_eps B3.unitIdx
    rw [fpSum_single hp3_0 D3.unitIdx] at hm
    · rw [hD3eps, if_pos rfl, fpMul_one, hB3eps, if_pos rfl] at hm; exact hm
    · intro n hn; rw [hD3eps, if_neg hn, fpMul_zero]
  have hg_gl : ∀ a' b' : Fin D3.dim,
      fpSum hp3_0 (fun n => fpMul (g n) (D3.delta n a' b')) = fpMul (g a') (g b') := by
    intro a' b'
    have hm := f.map_delta B3.unitIdx a' b'
    rw [fpSum_single hp3_0 B3.unitIdx] at hm
    · rw [fpSum_single hp3_0 B3.unitIdx] at hm
      · rw [hB3.2.1, if_pos ⟨rfl, rfl⟩, fpOne_mul hp3_1] at hm; exact hm
      · intro b hb; rw [hB3.2.1, if_neg (fun h => hb h.2), fpZero_mul]
    · intro a ha; apply fpSum_eq_zero; intro b; rw [hB3.2.1, if_neg (fun h => ha h.1), fpZero_mul]
  have hto : ∀ n, f.toMat B3.unitIdx n = if n = D3.unitIdx then fpOne hp3_1 else fpZero hp3_0 := by
    by_cases hex : ∃ n : Fin D3.dim, n ≠ D3.unitIdx ∧ g n ≠ fpZero hp3_0
    · exfalso
      obtain ⟨m0, ⟨hm0_ne, hm0_nz⟩, hm0_max⟩ :=
        exists_max_fin degD3 (fun n => n ≠ D3.unitIdx ∧ g n ≠ fpZero hp3_0) hex
      have hdeg_pos : 0 < degD3 m0 := by
        by_cases h0 : degD3 m0 = 0
        · exact absurd ((degD3_zero_iff m0).mp h0) hm0_ne
        · omega
      have hgl := hg_gl m0 m0
      have hL0 : fpSum hp3_0 (fun n => fpMul (g n) (D3.delta n m0 m0)) = fpZero hp3_0 := by
        apply fpSum_eq_zero; intro n
        by_cases hgn : g n = fpZero hp3_0
        · rw [hgn, fpZero_mul]
        · have hdeg_le : degD3 n ≤ degD3 m0 := by
            by_cases hn1 : n = D3.unitIdx
            · rw [(degD3_zero_iff n).mpr hn1]; exact Nat.zero_le _
            · exact hm0_max n ⟨hn1, hgn⟩
          have hd0 : D3.delta n m0 m0 = fpZero hp3_0 := by
            by_cases hdz : D3.delta n m0 m0 = fpZero hp3_0
            · exact hdz
            · exfalso; have := D3_delta_preserves_deg n m0 m0 hdz; omega
          rw [hd0, fpMul_zero]
      rw [hL0] at hgl
      have hsq : ∀ a : Fin 3, a ≠ fpZero hp3_0 → fpMul a a ≠ fpZero hp3_0 := by decide
      exact hsq (g m0) hm0_nz hgl.symm
    · intro n
      by_cases hn : n = D3.unitIdx
      · rw [if_pos hn, hn]; exact hg_eps
      · rw [if_neg hn]
        by_cases hgn : g n = fpZero hp3_0
        · exact hgn
        · exact absurd ⟨n, hn, hgn⟩ hex
  refine ⟨hto, fun m => ?_⟩
  have hl := f.left_inv B3.unitIdx m
  rw [fpSum_single hp3_0 D3.unitIdx] at hl
  · rw [hto D3.unitIdx, if_pos rfl, fpOne_mul hp3_1] at hl
    rw [hl]
    by_cases hm : m = B3.unitIdx
    · rw [if_pos hm, if_pos hm.symm]
    · rw [if_neg hm, if_neg (fun h => hm h.symm)]
  · intro n hn; rw [hto n, if_neg hn, fpZero_mul]

private theorem coalgIso_B3_D3_transport_ext2 (f : CoalgIso hp3_1 B3 D3)
    (hAtMost : Ext2DimAtMost hp3_1 B3 13) :
    Ext2DimAtMost hp3_1 D3 13 := by
  have hB3eps : HasStdEps hp3_1 B3 := heisenbergCoalg_hasStdEps hp3_1 h9_0
  have hD3eps : HasStdEps hp3_1 D3 :=
    coalgTensor_hasStdEps (heisenbergCoalg_hasStdEps hp3_1 hp3_0) (heisenbergCoalg_hasStdEps hp3_1 hp3_0)
  have ⟨htoU, hinvU⟩ := coalgIso_B3_D3_preserves_unit f
  have htoEps : ∀ m, f.toMat m D3.unitIdx = B3.eps m := by
    intro m; have hm := f.map_eps m
    rw [fpSum_single hp3_0 D3.unitIdx] at hm
    · rw [hD3eps, if_pos rfl, fpMul_one] at hm; exact hm
    · intro n hn; rw [hD3eps, if_neg hn, fpMul_zero]
  have hinvEps : ∀ n, f.invMat n B3.unitIdx = D3.eps n := by
    intro n
    have h1 : fpSum hp3_0 (fun m => fpMul (f.invMat n m) (B3.eps m)) = D3.eps n := by
      have h2 : fpSum hp3_0 (fun m => fpMul (f.invMat n m) (fpSum hp3_0 (fun k => fpMul (f.toMat m k) (D3.eps k)))) = D3.eps n := by
        have h3 : ∀ m, fpMul (f.invMat n m) (fpSum hp3_0 (fun k => fpMul (f.toMat m k) (D3.eps k))) =
            fpSum hp3_0 (fun k => fpMul (fpMul (f.invMat n m) (f.toMat m k)) (D3.eps k)) := by
          intro m; rw [← fpSum_mul_left]; apply fpSum_congr; intro k; rw [fpMul_assoc]
        rw [fpSum_congr hp3_0 h3, fpSum_swap hp3_0, fpSum_single hp3_0 n]
        · rw [fpSum_mul_right, f.right_inv n n, if_pos rfl, fpOne_mul hp3_1]
        · intro k hk; rw [fpSum_mul_right, f.right_inv n k, if_neg (fun h => hk h.symm), fpZero_mul]
      rw [← h2]; apply fpSum_congr; intro m; rw [f.map_eps m]
    rw [fpSum_single hp3_0 B3.unitIdx] at h1
    · rw [hB3eps, if_pos rfl, fpMul_one] at h1; exact h1
    · intro m hm; rw [hB3eps, if_neg hm, fpMul_zero]
  -- Core redDelta compatibility for toMat
  have hred_to : ∀ (m : Fin B3.dim) (a' b' : Fin D3.dim),
      fpSum hp3_0 (fun n => fpMul (f.toMat m n) (redDelta hp3_1 D3 n a' b')) =
      fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (redDelta hp3_1 B3 m a b) (fpMul (f.toMat a a') (f.toMat b b')))) := by
    intro m a' b'
    unfold redDelta
    have hL : fpSum hp3_0 (fun n => fpMul (f.toMat m n)
          (fpAdd (fpSub (fpSub (D3.delta n a' b') (if a' = n ∧ b' = D3.unitIdx then fpOne hp3_1 else fpZero hp3_0))
                        (if a' = D3.unitIdx ∧ b' = n then fpOne hp3_1 else fpZero hp3_0))
                 (if a' = D3.unitIdx ∧ b' = D3.unitIdx then D3.eps n else fpZero hp3_0))) =
        fpAdd (fpSub (fpSub (fpSum hp3_0 (fun n => fpMul (f.toMat m n) (D3.delta n a' b')))
                            (if b' = D3.unitIdx then f.toMat m a' else fpZero hp3_0))
                     (if a' = D3.unitIdx then f.toMat m b' else fpZero hp3_0))
              (if a' = D3.unitIdx ∧ b' = D3.unitIdx then B3.eps m else fpZero hp3_0) := by
      have hsplit : ∀ n, fpMul (f.toMat m n)
            (fpAdd (fpSub (fpSub (D3.delta n a' b') (if a' = n ∧ b' = D3.unitIdx then fpOne hp3_1 else fpZero hp3_0))
                          (if a' = D3.unitIdx ∧ b' = n then fpOne hp3_1 else fpZero hp3_0))
                   (if a' = D3.unitIdx ∧ b' = D3.unitIdx then D3.eps n else fpZero hp3_0)) =
          fpAdd (fpSub (fpSub (fpMul (f.toMat m n) (D3.delta n a' b'))
                              (fpMul (f.toMat m n) (if a' = n ∧ b' = D3.unitIdx then fpOne hp3_1 else fpZero hp3_0)))
                       (fpMul (f.toMat m n) (if a' = D3.unitIdx ∧ b' = n then fpOne hp3_1 else fpZero hp3_0)))
                (fpMul (f.toMat m n) (if a' = D3.unitIdx ∧ b' = D3.unitIdx then D3.eps n else fpZero hp3_0)) := by
        intro n; rw [fpMul_add, fpMul_sub hp3_0, fpMul_sub hp3_0]
      rw [fpSum_congr hp3_0 hsplit, fpSum_add, fpSum_sub, fpSum_sub]
      apply congrArg₂ fpAdd
      · apply congrArg₂ fpSub
        · apply congrArg₂ fpSub
          · rfl
          rw [fpSum_single hp3_0 a']
          · by_cases hb : b' = D3.unitIdx
            · rw [if_pos hb, if_pos ⟨rfl, hb⟩, fpMul_one]
            · rw [if_neg hb, if_neg (fun h : a' = a' ∧ b' = D3.unitIdx => hb h.2), fpMul_zero]
          · intro n hn; rw [if_neg (fun h => hn h.1.symm), fpMul_zero]
        · rw [fpSum_single hp3_0 b']
          · by_cases ha : a' = D3.unitIdx
            · rw [if_pos ha, if_pos ⟨ha, rfl⟩, fpMul_one]
            · rw [if_neg ha, if_neg (fun h : a' = D3.unitIdx ∧ b' = b' => ha h.1), fpMul_zero]
          · intro n hn; rw [if_neg (fun h => hn h.2.symm), fpMul_zero]
      · by_cases hab : a' = D3.unitIdx ∧ b' = D3.unitIdx
        · rw [if_pos hab]
          have h4 : fpSum hp3_0 (fun n => fpMul (f.toMat m n) (if a' = D3.unitIdx ∧ b' = D3.unitIdx then D3.eps n else fpZero hp3_0)) =
              fpSum hp3_0 (fun n => fpMul (f.toMat m n) (D3.eps n)) := by
            apply fpSum_congr; intro n; rw [if_pos hab]
          rw [h4, f.map_eps m]
        · rw [if_neg hab]; apply fpSum_eq_zero; intro n; rw [if_neg hab, fpMul_zero]
    have hR : fpSum hp3_0 (fun a => fpSum hp3_0 (fun b =>
          fpMul (fpAdd (fpSub (fpSub (B3.delta m a b) (if a = m ∧ b = B3.unitIdx then fpOne hp3_1 else fpZero hp3_0))
                              (if a = B3.unitIdx ∧ b = m then fpOne hp3_1 else fpZero hp3_0))
                       (if a = B3.unitIdx ∧ b = B3.unitIdx then B3.eps m else fpZero hp3_0))
                (fpMul (f.toMat a a') (f.toMat b b')))) =
        fpAdd (fpSub (fpSub (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (B3.delta m a b) (fpMul (f.toMat a a') (f.toMat b b')))))
                            (if b' = D3.unitIdx then f.toMat m a' else fpZero hp3_0))
                     (if a' = D3.unitIdx then f.toMat m b' else fpZero hp3_0))
              (if a' = D3.unitIdx ∧ b' = D3.unitIdx then B3.eps m else fpZero hp3_0) := by
      have hsplit : ∀ a b,
          fpMul (fpAdd (fpSub (fpSub (B3.delta m a b) (if a = m ∧ b = B3.unitIdx then fpOne hp3_1 else fpZero hp3_0))
                              (if a = B3.unitIdx ∧ b = m then fpOne hp3_1 else fpZero hp3_0))
                       (if a = B3.unitIdx ∧ b = B3.unitIdx then B3.eps m else fpZero hp3_0))
                (fpMul (f.toMat a a') (f.toMat b b')) =
          fpAdd (fpSub (fpSub (fpMul (B3.delta m a b) (fpMul (f.toMat a a') (f.toMat b b')))
                              (fpMul (if a = m ∧ b = B3.unitIdx then fpOne hp3_1 else fpZero hp3_0) (fpMul (f.toMat a a') (f.toMat b b'))))
                       (fpMul (if a = B3.unitIdx ∧ b = m then fpOne hp3_1 else fpZero hp3_0) (fpMul (f.toMat a a') (f.toMat b b'))))
                (fpMul (if a = B3.unitIdx ∧ b = B3.unitIdx then B3.eps m else fpZero hp3_0) (fpMul (f.toMat a a') (f.toMat b b'))) := by
        intro a b; rw [fpAdd_mul, fpSub_mul hp3_0, fpSub_mul hp3_0]
      have hsplit2 : ∀ a, fpSum hp3_0 (fun b =>
            fpMul (fpAdd (fpSub (fpSub (B3.delta m a b) (if a = m ∧ b = B3.unitIdx then fpOne hp3_1 else fpZero hp3_0))
                                (if a = B3.unitIdx ∧ b = m then fpOne hp3_1 else fpZero hp3_0))
                         (if a = B3.unitIdx ∧ b = B3.unitIdx then B3.eps m else fpZero hp3_0))
                  (fpMul (f.toMat a a') (f.toMat b b'))) =
          fpAdd (fpSub (fpSub (fpSum hp3_0 (fun b => fpMul (B3.delta m a b) (fpMul (f.toMat a a') (f.toMat b b'))))
                              (fpSum hp3_0 (fun b => fpMul (if a = m ∧ b = B3.unitIdx then fpOne hp3_1 else fpZero hp3_0) (fpMul (f.toMat a a') (f.toMat b b')))))
                       (fpSum hp3_0 (fun b => fpMul (if a = B3.unitIdx ∧ b = m then fpOne hp3_1 else fpZero hp3_0) (fpMul (f.toMat a a') (f.toMat b b')))))
                (fpSum hp3_0 (fun b => fpMul (if a = B3.unitIdx ∧ b = B3.unitIdx then B3.eps m else fpZero hp3_0) (fpMul (f.toMat a a') (f.toMat b b')))) := by
        intro a; rw [fpSum_congr hp3_0 (hsplit a), fpSum_add, fpSum_sub, fpSum_sub]
      rw [fpSum_congr hp3_0 hsplit2, fpSum_add, fpSum_sub, fpSum_sub]
      apply congrArg₂ fpAdd
      · apply congrArg₂ fpSub
        · apply congrArg₂ fpSub
          · rfl
          rw [fpSum_single hp3_0 m]
          · rw [fpSum_single hp3_0 B3.unitIdx]
            · rw [if_pos ⟨rfl, rfl⟩, fpOne_mul hp3_1, htoU b']
              split; rw [fpMul_one]; rw [fpMul_zero]
            · intro b hb; rw [if_neg (fun h => hb h.2), fpZero_mul]
          · intro a ha; apply fpSum_eq_zero; intro b; rw [if_neg (fun h => ha h.1), fpZero_mul]
        · rw [fpSum_single hp3_0 B3.unitIdx]
          · rw [fpSum_single hp3_0 m]
            · rw [if_pos ⟨rfl, rfl⟩, fpOne_mul hp3_1, htoU a']
              split; rw [fpOne_mul hp3_1]; rw [fpZero_mul]
            · intro b hb; rw [if_neg (fun h => hb h.2), fpZero_mul]
          · intro a ha; apply fpSum_eq_zero; intro b; rw [if_neg (fun h => ha h.1), fpZero_mul]
      · rw [fpSum_single hp3_0 B3.unitIdx]
        · rw [fpSum_single hp3_0 B3.unitIdx]
          · rw [if_pos ⟨rfl, rfl⟩, htoU a', htoU b']
            by_cases ha : a' = D3.unitIdx
            · by_cases hb : b' = D3.unitIdx
              · rw [if_pos ha, if_pos hb, if_pos ⟨ha, hb⟩, fpMul_one, fpMul_one]
              · rw [if_pos ha, if_neg hb, if_neg (fun h : a' = D3.unitIdx ∧ b' = D3.unitIdx => hb h.2), fpMul_zero, fpMul_zero]
            · rw [if_neg ha, if_neg (fun h : a' = D3.unitIdx ∧ b' = D3.unitIdx => ha h.1), fpZero_mul, fpMul_zero]
          · intro b hb; rw [if_neg (fun h => hb h.2), fpZero_mul]
        · intro a ha; apply fpSum_eq_zero; intro b; rw [if_neg (fun h => ha h.1), fpZero_mul]
    rw [hL, hR, f.map_delta m a' b']
  -- Derived redDelta compatibility for invMat:
  -- ∑ m, invMat n0 m * redDelta B3 m a0 b0 = ∑ x y, redDelta D3 n0 x y * invMat x a0 * invMat y b0
  have hred_inv : ∀ (n0 : Fin D3.dim) (a0 b0 : Fin B3.dim),
      fpSum hp3_0 (fun m => fpMul (f.invMat n0 m) (redDelta hp3_1 B3 m a0 b0)) =
      fpSum hp3_0 (fun x => fpSum hp3_0 (fun y => fpMul (redDelta hp3_1 D3 n0 x y) (fpMul (f.invMat x a0) (f.invMat y b0)))) := by
    intro n0 a0 b0
    -- Multiply hred_to m x y by invMat n0 m * invMat x a0 * invMat y b0 and sum over m, x, y
    have hL : fpSum hp3_0 (fun x => fpSum hp3_0 (fun y =>
          fpMul (fpSum hp3_0 (fun m => fpMul (f.invMat n0 m) (fpSum hp3_0 (fun n => fpMul (f.toMat m n) (redDelta hp3_1 D3 n x y)))))
                (fpMul (f.invMat x a0) (f.invMat y b0)))) =
        fpSum hp3_0 (fun x => fpSum hp3_0 (fun y => fpMul (redDelta hp3_1 D3 n0 x y) (fpMul (f.invMat x a0) (f.invMat y b0)))) := by
      apply fpSum_congr; intro x; apply fpSum_congr; intro y; apply congrArg (fun t => fpMul t (fpMul (f.invMat x a0) (f.invMat y b0)))
      have h1 : ∀ m, fpMul (f.invMat n0 m) (fpSum hp3_0 (fun n => fpMul (f.toMat m n) (redDelta hp3_1 D3 n x y))) =
          fpSum hp3_0 (fun n => fpMul (fpMul (f.invMat n0 m) (f.toMat m n)) (redDelta hp3_1 D3 n x y)) := by
        intro m; rw [← fpSum_mul_left]; apply fpSum_congr; intro n; rw [fpMul_assoc]
      rw [fpSum_congr hp3_0 h1, fpSum_swap hp3_0, fpSum_single hp3_0 n0]
      · rw [fpSum_mul_right, f.right_inv n0 n0, if_pos rfl, fpOne_mul hp3_1]
      · intro n hn; rw [fpSum_mul_right, f.right_inv n0 n, if_neg (fun h => hn h.symm), fpZero_mul]
    have hR : fpSum hp3_0 (fun x => fpSum hp3_0 (fun y =>
          fpMul (fpSum hp3_0 (fun m => fpMul (f.invMat n0 m) (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (redDelta hp3_1 B3 m a b) (fpMul (f.toMat a x) (f.toMat b y)))))))
                (fpMul (f.invMat x a0) (f.invMat y b0)))) =
        fpSum hp3_0 (fun m => fpMul (f.invMat n0 m) (redDelta hp3_1 B3 m a0 b0)) := by
      have h1 : ∀ x y,
          fpMul (fpSum hp3_0 (fun m => fpMul (f.invMat n0 m) (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (redDelta hp3_1 B3 m a b) (fpMul (f.toMat a x) (f.toMat b y)))))))
                (fpMul (f.invMat x a0) (f.invMat y b0)) =
          fpSum hp3_0 (fun m => fpSum hp3_0 (fun a => fpSum hp3_0 (fun b =>
            fpMul (fpMul (f.invMat n0 m) (redDelta hp3_1 B3 m a b))
                  (fpMul (fpMul (f.toMat a x) (f.invMat x a0)) (fpMul (f.toMat b y) (f.invMat y b0)))))) := by
        intro x y
        rw [← fpSum_mul_right]; apply fpSum_congr; intro m
        rw [← fpSum_mul_left, ← fpSum_mul_right]; apply fpSum_congr; intro a
        rw [← fpSum_mul_left, ← fpSum_mul_right]; apply fpSum_congr; intro b
        generalize f.invMat n0 m = t1; generalize redDelta hp3_1 B3 m a b = t2
        generalize f.toMat a x = t3; generalize f.toMat b y = t4
        generalize f.invMat x a0 = t5; generalize f.invMat y b0 = t6
        calc fpMul (fpMul t1 (fpMul t2 (fpMul t3 t4))) (fpMul t5 t6)
            = fpMul (fpMul t1 t2) (fpMul (fpMul t3 t4) (fpMul t5 t6)) := by rw [← fpMul_assoc t1 t2, fpMul_assoc (fpMul t1 t2)]
          _ = fpMul (fpMul t1 t2) (fpMul (fpMul t3 t5) (fpMul t4 t6)) := by
                apply congrArg (fpMul _); rw [fpMul_assoc t3, ← fpMul_assoc t4, fpMul_comm t4 t5, fpMul_assoc t5, ← fpMul_assoc t3]
      have h2 : ∀ x, fpSum hp3_0 (fun y =>
            fpMul (fpSum hp3_0 (fun m => fpMul (f.invMat n0 m) (fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (redDelta hp3_1 B3 m a b) (fpMul (f.toMat a x) (f.toMat b y)))))))
                  (fpMul (f.invMat x a0) (f.invMat y b0))) =
          fpSum hp3_0 (fun m => fpSum hp3_0 (fun a => fpSum hp3_0 (fun b =>
            fpMul (fpMul (f.invMat n0 m) (redDelta hp3_1 B3 m a b))
                  (fpMul (fpMul (f.toMat a x) (f.invMat x a0)) (if b = b0 then fpOne hp3_1 else fpZero hp3_0))))) := by
        intro x
        rw [fpSum_congr hp3_0 (h1 x), fpSum_swap hp3_0]; apply fpSum_congr; intro m
        rw [fpSum_swap hp3_0]; apply fpSum_congr; intro a
        rw [fpSum_swap hp3_0]; apply fpSum_congr; intro b
        rw [fpSum_mul_left, fpSum_mul_left, f.left_inv b b0]
      rw [fpSum_congr hp3_0 h2, fpSum_swap hp3_0]; apply fpSum_congr; intro m
      rw [fpSum_swap hp3_0, fpSum_single hp3_0 a0]
      · rw [fpSum_swap hp3_0, fpSum_single hp3_0 b0]
        · rw [fpSum_mul_left, fpSum_mul_right, f.left_inv a0 a0, if_pos rfl, if_pos rfl, fpMul_one, fpMul_one]
        · intro b hb; apply fpSum_eq_zero; intro x; rw [if_neg hb, fpMul_zero, fpMul_zero]
      · intro a ha; rw [fpSum_swap hp3_0]; apply fpSum_eq_zero; intro b
        rw [fpSum_mul_left, fpSum_mul_right, f.left_inv a a0, if_neg ha, fpZero_mul, fpMul_zero]
    rw [← hR, ← hL]
    apply fpSum_congr; intro x; apply fpSum_congr; intro y; apply congrArg (fun t => fpMul t (fpMul (f.invMat x a0) (f.invMat y b0)))
    apply fpSum_congr; intro m; apply congrArg (fpMul (f.invMat n0 m)); exact (hred_to m x y).symm
  -- Pullback map on 2-cochains
  let pull2 : (Fin D3.dim → Fin D3.dim → Fin 3) → (Fin B3.dim → Fin B3.dim → Fin 3) :=
    fun w a b => fpSum hp3_0 (fun x => fpSum hp3_0 (fun y => fpMul (fpMul (f.invMat x a) (f.invMat y b)) (w x y)))
  obtain ⟨Φ, hΦ_add, hΦ_smul, hΦ_ker⟩ := hAtMost
  refine ⟨fun w => Φ (pull2 w), ?_, ?_, ?_⟩
  · intro w1 w2 r
    have heq : pull2 (fun a b => fpAdd (w1 a b) (w2 a b)) = fun a b => fpAdd (pull2 w1 a b) (pull2 w2 a b) := by
      funext a b; unfold pull2
      rw [← fpSum_add]; apply fpSum_congr; intro x
      rw [← fpSum_add]; apply fpSum_congr; intro y; rw [fpMul_add]
    change Φ (pull2 _) r = _; rw [heq]; exact hΦ_add (pull2 w1) (pull2 w2) r
  · intro c w r
    have heq : pull2 (fun a b => fpMul c (w a b)) = fun a b => fpMul c (pull2 w a b) := by
      funext a b; unfold pull2
      rw [← fpSum_mul_left]; apply fpSum_congr; intro x
      rw [← fpSum_mul_left]; apply fpSum_congr; intro y
      rw [← fpMul_assoc, fpMul_comm _ c, fpMul_assoc]
    change Φ (pull2 _) r = _; rw [heq]; exact hΦ_smul c (pull2 w) r
  · intro w hcoc hzero
    have hpull_coc : IsCobar2Cocycle hp3_1 B3 (pull2 w) := by
      have hw := (inAug2_std_iff hD3eps w).mp hcoc.1
      refine ⟨(inAug2_std_iff hB3eps (pull2 w)).mpr ⟨?_, ?_⟩, fun a b c => ?_⟩
      · intro b; unfold pull2
        apply fpSum_eq_zero; intro x; apply fpSum_eq_zero; intro y
        rw [hinvEps x, hD3eps]
        by_cases hx : x = D3.unitIdx
        · rw [if_pos hx, hx, hw.1 y, fpMul_zero]
        · rw [if_neg hx, fpZero_mul, fpZero_mul]
      · intro a; unfold pull2
        apply fpSum_eq_zero; intro x; apply fpSum_eq_zero; intro y
        rw [hinvEps y, hD3eps]
        by_cases hy : y = D3.unitIdx
        · rw [if_pos hy, hy, hw.2 x, fpMul_zero]
        · rw [if_neg hy, fpMul_zero, fpZero_mul]
      · unfold cobarD2; dsimp only
        have hL : fpSum hp3_0 (fun m => fpMul (pull2 w m c) (redDelta hp3_1 B3 m a b)) =
            fpSum hp3_0 (fun u => fpSum hp3_0 (fun v => fpSum hp3_0 (fun z =>
              fpMul (fpMul (fpMul (f.invMat u a) (f.invMat v b)) (f.invMat z c))
                    (fpSum hp3_0 (fun x => fpMul (w x z) (redDelta hp3_1 D3 x u v)))))) := by
          unfold pull2
          have h1 : ∀ m, fpMul (fpSum hp3_0 (fun x => fpSum hp3_0 (fun z => fpMul (fpMul (f.invMat x m) (f.invMat z c)) (w x z)))) (redDelta hp3_1 B3 m a b) =
              fpSum hp3_0 (fun x => fpSum hp3_0 (fun z => fpMul (fpMul (f.invMat z c) (w x z)) (fpMul (f.invMat x m) (redDelta hp3_1 B3 m a b)))) := by
            intro m
            rw [← fpSum_mul_right]; apply fpSum_congr; intro x
            rw [← fpSum_mul_right]; apply fpSum_congr; intro z
            generalize f.invMat x m = t1; generalize f.invMat z c = t2; generalize w x z = t3; generalize redDelta hp3_1 B3 m a b = t4
            rw [fpMul_comm t1 t2, fpMul_assoc t2 t1 t3, fpMul_comm t1 t3, ← fpMul_assoc t2 t3 t1, fpMul_assoc (fpMul t2 t3) t1 t4]
          rw [fpSum_congr hp3_0 h1, fpSum_swap hp3_0]
          have h2 : ∀ x, fpSum hp3_0 (fun m => fpSum hp3_0 (fun z => fpMul (fpMul (f.invMat z c) (w x z)) (fpMul (f.invMat x m) (redDelta hp3_1 B3 m a b)))) =
              fpSum hp3_0 (fun u => fpSum hp3_0 (fun v => fpSum hp3_0 (fun z =>
                fpMul (fpMul (fpMul (f.invMat u a) (f.invMat v b)) (f.invMat z c)) (fpMul (w x z) (redDelta hp3_1 D3 x u v))))) := by
            intro x
            rw [fpSum_swap hp3_0]
            have h2a : ∀ z, fpSum hp3_0 (fun m => fpMul (fpMul (f.invMat z c) (w x z)) (fpMul (f.invMat x m) (redDelta hp3_1 B3 m a b))) =
                fpSum hp3_0 (fun u => fpSum hp3_0 (fun v =>
                  fpMul (fpMul (fpMul (f.invMat u a) (f.invMat v b)) (f.invMat z c)) (fpMul (w x z) (redDelta hp3_1 D3 x u v)))) := by
              intro z
              rw [fpSum_mul_left, hred_inv x a b, ← fpSum_mul_left]; apply fpSum_congr; intro u
              rw [← fpSum_mul_left]; apply fpSum_congr; intro v
              generalize f.invMat z c = t1; generalize w x z = t2; generalize redDelta hp3_1 D3 x u v = t3
              generalize fpMul (f.invMat u a) (f.invMat v b) = t4
              rw [fpMul_comm t3 t4, ← fpMul_assoc (fpMul t1 t2) t4 t3, fpMul_comm (fpMul t1 t2) t4,
                  ← fpMul_assoc t4 t1 t2, fpMul_assoc (fpMul t4 t1) t2 t3]
            rw [fpSum_congr hp3_0 h2a, fpSum_swap hp3_0]; apply fpSum_congr; intro u; rw [fpSum_swap hp3_0]
          rw [fpSum_congr hp3_0 h2, fpSum_swap hp3_0]; apply fpSum_congr; intro u
          rw [fpSum_swap hp3_0]; apply fpSum_congr; intro v
          rw [fpSum_swap hp3_0]; apply fpSum_congr; intro z
          rw [fpSum_mul_left]
        have hR : fpSum hp3_0 (fun m => fpMul (pull2 w a m) (redDelta hp3_1 B3 m b c)) =
            fpSum hp3_0 (fun u => fpSum hp3_0 (fun v => fpSum hp3_0 (fun z =>
              fpMul (fpMul (fpMul (f.invMat u a) (f.invMat v b)) (f.invMat z c))
                    (fpSum hp3_0 (fun y => fpMul (w u y) (redDelta hp3_1 D3 y v z)))))) := by
          unfold pull2
          have h1 : ∀ m, fpMul (fpSum hp3_0 (fun u => fpSum hp3_0 (fun y => fpMul (fpMul (f.invMat u a) (f.invMat y m)) (w u y)))) (redDelta hp3_1 B3 m b c) =
              fpSum hp3_0 (fun u => fpSum hp3_0 (fun y => fpMul (fpMul (f.invMat u a) (w u y)) (fpMul (f.invMat y m) (redDelta hp3_1 B3 m b c)))) := by
            intro m
            rw [← fpSum_mul_right]; apply fpSum_congr; intro u
            rw [← fpSum_mul_right]; apply fpSum_congr; intro y
            generalize f.invMat u a = t1; generalize f.invMat y m = t2; generalize w u y = t3; generalize redDelta hp3_1 B3 m b c = t4
            rw [fpMul_assoc t1 t2 t3, fpMul_comm t2 t3, ← fpMul_assoc t1 t3 t2, fpMul_assoc (fpMul t1 t3) t2 t4]
          rw [fpSum_congr hp3_0 h1, fpSum_swap hp3_0]; apply fpSum_congr; intro u
          rw [fpSum_swap hp3_0]
          have h2 : ∀ y, fpSum hp3_0 (fun m => fpMul (fpMul (f.invMat u a) (w u y)) (fpMul (f.invMat y m) (redDelta hp3_1 B3 m b c))) =
              fpSum hp3_0 (fun v => fpSum hp3_0 (fun z =>
                fpMul (fpMul (fpMul (f.invMat u a) (f.invMat v b)) (f.invMat z c)) (fpMul (w u y) (redDelta hp3_1 D3 y v z)))) := by
            intro y
            rw [fpSum_mul_left, hred_inv y b c, ← fpSum_mul_left]; apply fpSum_congr; intro v
            rw [← fpSum_mul_left]; apply fpSum_congr; intro z
            generalize f.invMat u a = t1; generalize w u y = t2; generalize redDelta hp3_1 D3 y v z = t3
            generalize f.invMat v b = t4; generalize f.invMat z c = t5
            calc fpMul (fpMul t1 t2) (fpMul t3 (fpMul t4 t5))
                = fpMul t1 (fpMul (fpMul t4 t5) (fpMul t2 t3)) := by
                    rw [fpMul_assoc t1 t2, fpMul_comm t3 (fpMul t4 t5), ← fpMul_assoc t2 (fpMul t4 t5) t3,
                        fpMul_comm t2 (fpMul t4 t5), fpMul_assoc (fpMul t4 t5) t2 t3]
              _ = fpMul (fpMul (fpMul t1 t4) t5) (fpMul t2 t3) := by
                    rw [← fpMul_assoc t1 (fpMul t4 t5), ← fpMul_assoc t1 t4 t5]
          rw [fpSum_congr hp3_0 h2, fpSum_swap hp3_0]; apply fpSum_congr; intro v
          rw [fpSum_swap hp3_0]; apply fpSum_congr; intro z
          rw [fpSum_mul_left]
        rw [hL, hR, ← fpSum_sub]
        apply fpSum_eq_zero; intro u; rw [← fpSum_sub]
        apply fpSum_eq_zero; intro v; rw [← fpSum_sub]
        apply fpSum_eq_zero; intro z; rw [← fpMul_sub hp3_0]
        have hc := hcoc.2 u v z; unfold cobarD2 at hc
        rw [hc, fpMul_zero]
    obtain ⟨v, hv_aug, hv_eq⟩ := hΦ_ker (pull2 w) hpull_coc hzero
    let v' : Fin D3.dim → Fin 3 := fun n => fpSum hp3_0 (fun m => fpMul (v m) (f.toMat m n))
    refine ⟨v', (inAug_std_iff hD3eps v').mpr ?_, fun a' b' => ?_⟩
    · unfold v'
      rw [fpSum_single hp3_0 B3.unitIdx]
      · rw [htoEps B3.unitIdx, hB3eps, if_pos rfl, fpMul_one]
        exact (inAug_std_iff hB3eps v).mp hv_aug
      · intro m hm; rw [htoEps m, hB3eps, if_neg hm, fpMul_zero]
    · unfold cobarD1 v'
      have h1 : fpSum hp3_0 (fun n => fpMul (fpSum hp3_0 (fun m => fpMul (v m) (f.toMat m n))) (redDelta hp3_1 D3 n a' b')) =
          fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (cobarD1 hp3_1 B3 v a b) (fpMul (f.toMat a a') (f.toMat b b')))) := by
        have h1a : ∀ n, fpMul (fpSum hp3_0 (fun m => fpMul (v m) (f.toMat m n))) (redDelta hp3_1 D3 n a' b') =
            fpSum hp3_0 (fun m => fpMul (v m) (fpMul (f.toMat m n) (redDelta hp3_1 D3 n a' b'))) := by
          intro n; rw [← fpSum_mul_right]; apply fpSum_congr; intro m; rw [fpMul_assoc]
        rw [fpSum_congr hp3_0 h1a, fpSum_swap hp3_0]
        have h1b : ∀ m, fpSum hp3_0 (fun n => fpMul (v m) (fpMul (f.toMat m n) (redDelta hp3_1 D3 n a' b'))) =
            fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (fpMul (v m) (redDelta hp3_1 B3 m a b)) (fpMul (f.toMat a a') (f.toMat b b')))) := by
          intro m
          rw [fpSum_mul_left, hred_to m a' b', ← fpSum_mul_left]; apply fpSum_congr; intro a
          rw [← fpSum_mul_left]; apply fpSum_congr; intro b; rw [fpMul_assoc]
        rw [fpSum_congr hp3_0 h1b, fpSum_swap hp3_0]; apply fpSum_congr; intro a
        rw [fpSum_swap hp3_0]; apply fpSum_congr; intro b
        rw [fpSum_mul_right]; rfl
      rw [h1]
      have h2 : fpSum hp3_0 (fun a => fpSum hp3_0 (fun b => fpMul (pull2 w a b) (fpMul (f.toMat a a') (f.toMat b b')))) = w a' b' := by
        unfold pull2
        have h2a : ∀ a b, fpMul (fpSum hp3_0 (fun x => fpSum hp3_0 (fun y => fpMul (fpMul (f.invMat x a) (f.invMat y b)) (w x y))))
              (fpMul (f.toMat a a') (f.toMat b b')) =
            fpSum hp3_0 (fun x => fpSum hp3_0 (fun y => fpMul (fpMul (fpMul (f.invMat x a) (f.toMat a a')) (fpMul (f.invMat y b) (f.toMat b b'))) (w x y))) := by
          intro a b
          rw [← fpSum_mul_right]; apply fpSum_congr; intro x
          rw [← fpSum_mul_right]; apply fpSum_congr; intro y
          generalize f.invMat x a = t1; generalize f.invMat y b = t2; generalize w x y = t3
          generalize f.toMat a a' = t4; generalize f.toMat b b' = t5
          calc fpMul (fpMul (fpMul t1 t2) t3) (fpMul t4 t5)
              = fpMul (fpMul (fpMul t1 t2) (fpMul t4 t5)) t3 := by
                  rw [fpMul_assoc (fpMul t1 t2), fpMul_comm t3 (fpMul t4 t5), ← fpMul_assoc (fpMul t1 t2)]
            _ = fpMul (fpMul (fpMul t1 t4) (fpMul t2 t5)) t3 := by
                  apply congrArg (fun t => fpMul t _); rw [fpMul_assoc t1, ← fpMul_assoc t2, fpMul_comm t2 t4, fpMul_assoc t4, ← fpMul_assoc t1]
        have h2b : ∀ a, fpSum hp3_0 (fun b => fpMul (fpSum hp3_0 (fun x => fpSum hp3_0 (fun y => fpMul (fpMul (f.invMat x a) (f.invMat y b)) (w x y))))
              (fpMul (f.toMat a a') (f.toMat b b'))) =
            fpSum hp3_0 (fun x => fpMul (fpMul (f.invMat x a) (f.toMat a a')) (w x b')) := by
          intro a
          rw [fpSum_congr hp3_0 (h2a a), fpSum_swap hp3_0]; apply fpSum_congr; intro x
          rw [fpSum_swap hp3_0, fpSum_single hp3_0 b']
          · have h3 : ∀ b, fpMul (fpMul (fpMul (f.invMat x a) (f.toMat a a')) (fpMul (f.invMat b' b) (f.toMat b b'))) (w x b') =
                fpMul (fpMul (fpMul (f.invMat x a) (f.toMat a a')) (w x b')) (fpMul (f.invMat b' b) (f.toMat b b')) := by
              intro b; rw [fpMul_assoc, fpMul_comm (fpMul (f.invMat b' b) (f.toMat b b')), ← fpMul_assoc]
            rw [fpSum_congr hp3_0 h3, fpSum_mul_left, f.right_inv b' b', if_pos rfl, fpMul_one]
          · intro y hy
            have h3 : ∀ b, fpMul (fpMul (fpMul (f.invMat x a) (f.toMat a a')) (fpMul (f.invMat y b) (f.toMat b b'))) (w x y) =
                fpMul (fpMul (fpMul (f.invMat x a) (f.toMat a a')) (w x y)) (fpMul (f.invMat y b) (f.toMat b b')) := by
              intro b; rw [fpMul_assoc, fpMul_comm (fpMul (f.invMat y b) (f.toMat b b')), ← fpMul_assoc]
            rw [fpSum_congr hp3_0 h3, fpSum_mul_left, f.right_inv y b', if_neg hy, fpMul_zero]
        rw [fpSum_congr hp3_0 h2b, fpSum_swap hp3_0, fpSum_single hp3_0 a']
        · rw [fpSum_mul_right, f.right_inv a' a', if_pos rfl, fpOne_mul hp3_1]
        · intro x hx; rw [fpSum_mul_right, f.right_inv x a', if_neg hx, fpZero_mul]
      rw [← h2]
      apply fpSum_congr; intro a; apply fpSum_congr; intro b; rw [hv_eq a b]

/-! ### Constructive Gaussian Elimination over `𝔽₃` and Non-Isomorphism -/

private theorem fin3_exists_nonzero_ker :
    ∀ {m n : Nat} (A : Fin m → Fin n → Fin 3), m < n →
      ∃ c : Fin n → Fin 3, (∃ i, c i ≠ fpZero hp3_0) ∧
        ∀ j, fpSum hp3_0 (fun i => fpMul (A j i) (c i)) = fpZero hp3_0 := by
  intro m
  induction m with
  | zero =>
    intro n _ hlt
    refine ⟨fun i => if i = ⟨0, hlt⟩ then fpOne hp3_1 else fpZero hp3_0,
            ⟨⟨0, hlt⟩, by dsimp only; rw [if_pos rfl]; intro h; exact absurd (congrArg Fin.val h) (by decide)⟩, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro n A hlt
    by_cases hrow0 : ∃ i0 : Fin n, A ⟨0, Nat.zero_lt_succ k⟩ i0 ≠ fpZero hp3_0
    · obtain ⟨i0, hi0_nz⟩ := hrow0
      cases n with
      | zero => omega
      | succ n' =>
        have hlt' : k < n' := by omega
        let a : Fin 3 := A ⟨0, Nat.zero_lt_succ k⟩ i0
        have ha_sq : fpMul a a = fpOne hp3_1 := by
          have h : ∀ x : Fin 3, x ≠ fpZero hp3_0 → fpMul x x = fpOne hp3_1 := by decide
          exact h a hi0_nz
        let skip : Fin n' → Fin (n' + 1) := fun r =>
          if h : r.val < i0.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩
        have hskip_ne : ∀ r, skip r ≠ i0 := by
          intro r h; have hv := congrArg Fin.val h; unfold skip at hv
          split at hv <;> dsimp only at hv <;> omega
        have hskip_inj : ∀ r1 r2, skip r1 = skip r2 → r1 = r2 := by
          intro r1 r2 h; have hv := congrArg Fin.val h; unfold skip at hv
          apply Fin.ext; split at hv <;> split at hv <;> dsimp only at hv <;> omega
        let A' : Fin k → Fin n' → Fin 3 := fun j r =>
          fpSub (A j.succ (skip r)) (fpMul (fpMul (A j.succ i0) a) (A ⟨0, Nat.zero_lt_succ k⟩ (skip r)))
        obtain ⟨c', ⟨r0, hr0_nz⟩, hc'_ker⟩ := ih A' hlt'
        let c : Fin (n' + 1) → Fin 3 := fun i =>
          if h : i = i0 then
            fpNeg (fpMul a (fpSum hp3_0 (fun r : Fin n' => fpMul (A ⟨0, Nat.zero_lt_succ k⟩ (skip r)) (c' r))))
          else if hlti : i.val < i0.val then c' ⟨i.val, by omega⟩
          else c' ⟨i.val - 1, by have := i.isLt; have := i0.isLt; have hne : i.val ≠ i0.val := fun hv => h (Fin.ext hv); omega⟩
        have hc_skip : ∀ r, c (skip r) = c' r := by
          intro r; unfold c; rw [dif_neg (hskip_ne r)]
          by_cases h : r.val < i0.val
          · have hs : (skip r).val = r.val := by unfold skip; rw [dif_pos h]
            rw [dif_pos (by omega)]
            exact congrArg c' (Fin.ext hs)
          · have hs : (skip r).val = r.val + 1 := by unfold skip; rw [dif_neg h]
            rw [dif_neg (by omega)]
            exact congrArg c' (Fin.ext (by dsimp only; omega))
        have hc_i0 : c i0 = fpNeg (fpMul a (fpSum hp3_0 (fun r : Fin n' => fpMul (A ⟨0, Nat.zero_lt_succ k⟩ (skip r)) (c' r)))) := by
          unfold c; rw [dif_pos rfl]
        have hsum_decomp : ∀ f : Fin (n' + 1) → Fin 3,
            fpSum hp3_0 f = fpAdd (f i0) (fpSum hp3_0 (fun r : Fin n' => f (skip r))) := by
          intro f
          -- Show ∑_{i : Fin (n'+1)} f i = f i0 + ∑_{r : Fin n'} f (skip r) by rewriting via indicator sums
          have h1 : ∀ i : Fin (n' + 1),
              f i = fpAdd (if i = i0 then f i else fpZero hp3_0)
                          (fpSum hp3_0 (fun r : Fin n' => if i = skip r then f i else fpZero hp3_0)) := by
            intro i
            by_cases hi : i = i0
            · rw [if_pos hi]
              have hz : fpSum hp3_0 (fun r : Fin n' => if i = skip r then f i else fpZero hp3_0) = fpZero hp3_0 := by
                apply fpSum_eq_zero; intro r; rw [if_neg (fun h => hskip_ne r (hi ▸ h).symm)]
              rw [hz, fpAdd_zero]
            · rw [if_neg hi, fpZero_add]
              let r1 : Fin n' :=
                if hlti : i.val < i0.val then ⟨i.val, by omega⟩
                else ⟨i.val - 1, by have := i.isLt; have := i0.isLt; have hne : i.val ≠ i0.val := fun hv => hi (Fin.ext hv); omega⟩
              have hsr1 : skip r1 = i := by
                apply Fin.ext; unfold skip r1
                by_cases hlti : i.val < i0.val
                · rw [dif_pos hlti, dif_pos hlti]
                · rw [dif_neg hlti, dif_neg (by dsimp only; have hne : i.val ≠ i0.val := fun hv => hi (Fin.ext hv); omega)]
                  dsimp only; have hne : i.val ≠ i0.val := fun hv => hi (Fin.ext hv); omega
              rw [fpSum_single hp3_0 r1]
              · rw [if_pos hsr1.symm]
              · intro r hr; rw [if_neg (fun h => hr (hskip_inj r r1 (h.symm.trans hsr1.symm)))]
          rw [fpSum_congr hp3_0 h1, fpSum_add]
          congr 1
          · rw [fpSum_single hp3_0 i0]
            · rw [if_pos rfl]
            · intro i hi; rw [if_neg hi]
          · rw [fpSum_swap hp3_0]; apply fpSum_congr; intro r
            rw [fpSum_single hp3_0 (skip r)]
            · rw [if_pos rfl]
            · intro i hi; rw [if_neg hi]
        refine ⟨c, ⟨skip r0, by rw [hc_skip]; exact hr0_nz⟩, fun j => ?_⟩
        rw [hsum_decomp]
        cases j using Fin.cases with
        | zero =>
          change fpAdd (fpMul a (c i0)) (fpSum hp3_0 (fun r => fpMul (A ⟨0, Nat.zero_lt_succ k⟩ (skip r)) (c (skip r)))) = fpZero hp3_0
          rw [hc_i0, fpMul_neg hp3_0, ← fpMul_assoc, ha_sq, fpOne_mul hp3_1]
          have hcongr : fpSum hp3_0 (fun r => fpMul (A ⟨0, Nat.zero_lt_succ k⟩ (skip r)) (c (skip r))) =
              fpSum hp3_0 (fun r => fpMul (A ⟨0, Nat.zero_lt_succ k⟩ (skip r)) (c' r)) :=
            fpSum_congr hp3_0 (fun r => by rw [hc_skip])
          rw [hcongr, fpNeg_add hp3_0]
        | succ j' =>
          rw [hc_i0, fpMul_neg hp3_0, ← fpMul_assoc, ← fpSum_mul_left]
          have hcongr : fpSum hp3_0 (fun r => fpMul (A j'.succ (skip r)) (c (skip r))) =
              fpSum hp3_0 (fun r => fpMul (A j'.succ (skip r)) (c' r)) :=
            fpSum_congr hp3_0 (fun r => by rw [hc_skip])
          rw [hcongr, fpAdd_comm]
          have hsub : fpAdd (fpSum hp3_0 (fun r => fpMul (A j'.succ (skip r)) (c' r)))
                (fpNeg (fpSum hp3_0 (fun r => fpMul (fpMul (A j'.succ i0) a) (fpMul (A ⟨0, Nat.zero_lt_succ k⟩ (skip r)) (c' r))))) =
              fpSum hp3_0 (fun r => fpMul (A' j' r) (c' r)) := by
            change fpSub _ _ = _
            rw [← fpSum_sub]; apply fpSum_congr; intro r
            unfold A'; rw [fpSub_mul hp3_0, ← fpMul_assoc]
          rw [hsub]; exact hc'_ker j'
    · have hrow0_z : ∀ i, A ⟨0, Nat.zero_lt_succ k⟩ i = fpZero hp3_0 := by
        intro i; by_cases h : A ⟨0, Nat.zero_lt_succ k⟩ i = fpZero hp3_0
        · exact h
        · exact absurd ⟨i, h⟩ hrow0
      obtain ⟨c, hcnz, hcker⟩ := ih (fun j i => A j.succ i) (by omega)
      refine ⟨c, hcnz, fun j => ?_⟩
      cases j using Fin.cases with
      | zero => exact fpSum_eq_zero hp3_0 (fun i => by change fpMul (A ⟨0, Nat.zero_lt_succ k⟩ i) (c i) = fpZero hp3_0; rw [hrow0_z i, fpZero_mul])
      | succ j' => exact hcker j'

private theorem no_coalgIso_BStar3_HStarTensor :
    ¬ Nonempty (CoalgIso hp3_1 B3 D3) := by
  intro ⟨f⟩
  have hAtMost : Ext2DimAtMost hp3_1 D3 13 :=
    coalgIso_B3_D3_transport_ext2 f ext2DimAtMost_BStar3
  have hH3_is : IsCoalg hp3_1 (HStar 3 isOddPrime_3) :=
    heisenbergCoalg_isCoalg hp3_1 hp3_0 (isPPowerLike_prime isOddPrime_3)
  have hH3_eps : HasStdEps hp3_1 (HStar 3 isOddPrime_3) :=
    heisenbergCoalg_hasStdEps hp3_1 hp3_0
  have hAtLeast : Ext2DimAtLeast hp3_1 D3 14 :=
    ext2DimAtLeast_tensor (hD := hH3pos) isOddPrime_3 hH3_is hH3_is hH3_eps hH3_eps
      (ext1Dim_HStar 3 isOddPrime_3) (ext1Dim_HStar 3 isOddPrime_3)
      (ext2DimAtLeast_HStar_and_omegaZ 3 isOddPrime_3).1
      (ext2DimAtLeast_HStar_and_omegaZ 3 isOddPrime_3).1
      (by decide : 0 < 2)
  obtain ⟨Φ, hΦ_add, hΦ_smul, hΦ_ker⟩ := hAtMost
  obtain ⟨coc, hcoc_is, hcoc_ind⟩ := hAtLeast
  -- Linear map Φ applied to linear combinations of the 14 cocycles
  have hΦ_sum : ∀ {n : Nat} (g : Fin n → Fin D3.dim → Fin D3.dim → Fin 3) (r : Fin 13),
      Φ (fun a b => fpSum hp3_0 (fun i => g i a b)) r = fpSum hp3_0 (fun i => Φ (g i) r) := by
    intro n; induction n with
    | zero =>
      intro g r
      have hz : (fun a b => fpSum hp3_0 (fun i : Fin 0 => g i a b)) =
          fun a b => fpMul (fpZero hp3_0) ((fun _ _ => fpZero hp3_0) a b) := by
        funext a b; exact (fpZero_mul hp3_0 _).symm
      rw [hz, hΦ_smul, fpZero_mul]; rfl
    | succ k ih =>
      intro g r
      have hsplit : (fun a b => fpSum hp3_0 (fun i : Fin (k + 1) => g i a b)) =
          fun a b => fpAdd (g ⟨0, Nat.zero_lt_succ k⟩ a b) (fpSum hp3_0 (fun i : Fin k => g i.succ a b)) := by
        funext a b; rfl
      rw [hsplit, hΦ_add, ih (fun i => g i.succ) r]; rfl
  -- Cocycle linear combination is a cocycle
  have hcoc_sum : ∀ c : Fin 14 → Fin 3,
      IsCobar2Cocycle hp3_1 D3 (fun a b => fpSum hp3_0 (fun i => fpMul (c i) (coc i a b))) := by
    intro c
    have hD3eps : HasStdEps hp3_1 D3 := coalgTensor_hasStdEps hH3_eps hH3_eps
    refine ⟨(inAug2_std_iff hD3eps _).mpr ⟨?_, ?_⟩, fun a b d => ?_⟩
    · intro b; apply fpSum_eq_zero; intro i
      rw [((inAug2_std_iff hD3eps _).mp (hcoc_is i).1).1 b, fpMul_zero]
    · intro a; apply fpSum_eq_zero; intro i
      rw [((inAug2_std_iff hD3eps _).mp (hcoc_is i).1).2 a, fpMul_zero]
    · unfold cobarD2; dsimp only
      have hL : fpSum hp3_0 (fun x => fpMul (fpSum hp3_0 (fun i => fpMul (c i) (coc i x d))) (redDelta hp3_1 D3 x a b)) =
          fpSum hp3_0 (fun i => fpMul (c i) (fpSum hp3_0 (fun x => fpMul (coc i x d) (redDelta hp3_1 D3 x a b)))) := by
        have h1 : ∀ x, fpMul (fpSum hp3_0 (fun i => fpMul (c i) (coc i x d))) (redDelta hp3_1 D3 x a b) =
            fpSum hp3_0 (fun i => fpMul (c i) (fpMul (coc i x d) (redDelta hp3_1 D3 x a b))) := by
          intro x; rw [← fpSum_mul_right]; apply fpSum_congr; intro i; rw [fpMul_assoc]
        rw [fpSum_congr hp3_0 h1, fpSum_swap hp3_0]; apply fpSum_congr; intro i; rw [fpSum_mul_left]
      have hR : fpSum hp3_0 (fun y => fpMul (fpSum hp3_0 (fun i => fpMul (c i) (coc i a y))) (redDelta hp3_1 D3 y b d)) =
          fpSum hp3_0 (fun i => fpMul (c i) (fpSum hp3_0 (fun y => fpMul (coc i a y) (redDelta hp3_1 D3 y b d)))) := by
        have h1 : ∀ y, fpMul (fpSum hp3_0 (fun i => fpMul (c i) (coc i a y))) (redDelta hp3_1 D3 y b d) =
            fpSum hp3_0 (fun i => fpMul (c i) (fpMul (coc i a y) (redDelta hp3_1 D3 y b d))) := by
          intro y; rw [← fpSum_mul_right]; apply fpSum_congr; intro i; rw [fpMul_assoc]
        rw [fpSum_congr hp3_0 h1, fpSum_swap hp3_0]; apply fpSum_congr; intro i; rw [fpSum_mul_left]
      rw [hL, hR, ← fpSum_sub]
      apply fpSum_eq_zero; intro i; rw [← fpMul_sub hp3_0]
      have hc := (hcoc_is i).2 a b d; unfold cobarD2 at hc; rw [hc, fpMul_zero]
  -- Apply Gaussian elimination to the 13 × 14 matrix A r i := Φ (coc i) r
  let A : Fin 13 → Fin 14 → Fin 3 := fun r i => Φ (coc i) r
  obtain ⟨c, ⟨i0, hi0_nz⟩, hcker⟩ := fin3_exists_nonzero_ker A (by decide : 13 < 14)
  have hPhi_zero : ∀ r : Fin 13, Φ (fun a b => fpSum hp3_0 (fun i => fpMul (c i) (coc i a b))) r = fpZero hp3_0 := by
    intro r
    rw [hΦ_sum (fun i a b => fpMul (c i) (coc i a b)) r]
    have hcongr : fpSum hp3_0 (fun i => Φ (fun a b => fpMul (c i) (coc i a b)) r) =
        fpSum hp3_0 (fun i => fpMul (A r i) (c i)) := by
      apply fpSum_congr; intro i; rw [hΦ_smul (c i) (coc i) r, fpMul_comm]
    rw [hcongr]; exact hcker r
  have hcb := hΦ_ker _ (hcoc_sum c) hPhi_zero
  exact hi0_nz (hcoc_ind c hcb i0)

end OMA.S_mo_496024

open OMA.S_mo_496024 in
theorem OMA.solution : type_of% @OMA.S_mo_496024.main := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, ⟨isOddPrime_3, ext2DimAtMost_BStar3, no_coalgIso_BStar3_HStarTensor⟩⟩
  · have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    have hH_is : IsCoalg hp1 (HStar p hp) := heisenbergCoalg_isCoalg hp1 hp0 (isPPowerLike_prime hp)
    have hB_is : IsCoalg hp1 (BStar p hp) := heisenbergCoalg_isCoalg hp1 (Nat.mul_pos hp0 hp0) (isPPowerLike_sq hp)
    have hH_eps : HasStdEps hp1 (HStar p hp) := heisenbergCoalg_hasStdEps hp1 hp0
    exact ⟨hH_is, hB_is, ext1Dim_HStar p hp,
           ext1Dim_tensor hH_is hH_is hH_eps hH_eps (ext1Dim_HStar p hp) (ext1Dim_HStar p hp),
           ext1Dim_BStar p hp⟩
  · have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    have hH_is : IsCoalg hp1 (HStar p hp) := heisenbergCoalg_isCoalg hp1 hp0 (isPPowerLike_prime hp)
    have hH_eps : HasStdEps hp1 (HStar p hp) := heisenbergCoalg_hasStdEps hp1 hp0
    have hE2H := ext2DimAtLeast_HStar_and_omegaZ p hp
    exact ⟨hE2H.1,
           ext2DimAtLeast_tensor hp hH_is hH_is hH_eps hH_eps (ext1Dim_HStar p hp) (ext1Dim_HStar p hp)
             hE2H.1 hE2H.1 (by decide : 0 < 2),
           omegaZ_HStar_cocycle p hp,
           hE2H.2,
           omegaZ_BStar_kudo p hp,
           omegaZ_BStar_not_cocycle p hp⟩
