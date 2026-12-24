import OMAStatements.S_oeis_a329454

-- Reduction oeis-a329454.R2 of A329454: There are exactly three primes among a(n+i) + a(n+j), 0 <= i < j <= 3, for any n >= 0: lexicographically earliest such sequence of
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Existence of the lexicographically least admissible sequence (namespace A329454Prefix)
-- is copied from reductions/oeis-a329454.R1.lean by @Air-crypto.

namespace A329454Prefix
open OMA.S_oeis_a329454

private theorem extension {u w : ℕ} (huw : u < w) :
    ∃ x : ℕ, w < x ∧ 130 < x ∧ (w+x).Prime ∧ ¬ (u+x).Prime := by
  let d := w-u
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (d+1)
  have hd : 0 < d := Nat.sub_pos_of_lt huw
  have hnq : ¬ q ∣ d := fun h => (show ¬ q ≤ d by omega) (Nat.le_of_dvd hd h)
  have hc : d.Coprime q := (hqp.coprime_iff_not_dvd.mpr hnq).symm
  obtain ⟨p, hp, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (q+2*w+130) hqp.ne_zero hc
  refine ⟨p-w, by omega, by omega, by rwa [Nat.add_sub_of_le (by omega : w ≤ p)], ?_⟩
  intro hbad
  have hdvd : q ∣ p-d := (Nat.modEq_iff_dvd' (by omega : d ≤ p)).mp hmod.symm
  have heq : u+(p-w) = p-d := by dsimp [d]; omega
  rw [heq] at hbad
  rcases (Nat.dvd_prime hbad).mp hdvd with h | h <;> omega

private noncomputable def chooseNext (u w : ℕ) : ℕ :=
  if h : u < w then (extension h).choose else w+1

private theorem next_properties {u w : ℕ} (h : u < w) :
    w < chooseNext u w ∧ 130 < chooseNext u w ∧ (w + chooseNext u w).Prime ∧ ¬ (u + chooseNext u w).Prime := by
  unfold chooseNext
  rw [dif_pos h]
  exact (extension h).choose_spec

private noncomputable def path : ℕ → ℕ
  | 0 => 96
  | 1 => 97
  | 2 => 100
  | n+3 => chooseNext (path n) (path (n+2))

private theorem increasing_step : ∀ n : ℕ, path n < path (n+1)
  | 0 => by norm_num [path]
  | 1 => by norm_num [path]
  | n+2 => by
    rw [path]
    exact (next_properties ((increasing_step n).trans (increasing_step (n+1)))).1

private theorem path_mono : StrictMono path := strictMono_nat_of_lt_succ increasing_step

private theorem path_lower (n : ℕ) : 96 ≤ path n :=
  path_mono.monotone (Nat.zero_le n)

private theorem future_large (n : ℕ) (hn : 3 ≤ n) : 130 < path n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [path]
  exact (next_properties (path_mono (by omega : m < m+2))).2.1

private theorem adjacent_prime : ∀ n : ℕ, (path n + path (n+1)).Prime
  | 0 => by norm_num [path]
  | 1 => by norm_num [path]
  | n+2 => by
    rw [path]
    exact (next_properties (path_mono (by omega : n < n+2))).2.2.1

private theorem lag_three (n : ℕ) : ¬ (path n + path (n+3)).Prime := by
  rw [path]
  exact (next_properties (path_mono (by omega : n < n+2))).2.2.2

private theorem odd_adjacent (n : ℕ) : (path n + path (n+1)) % 2 = 1 := by
  rcases (adjacent_prime n).eq_two_or_odd with h | h
  · have := path_lower n
    omega
  · exact h

private theorem lag_two (n : ℕ) : ¬ (path n + path (n+2)).Prime := by
  have h := odd_adjacent n
  have h' := odd_adjacent (n+1)
  simp [Nat.add_assoc] at h'
  have hl := path_lower n
  intro hp
  rcases hp.eq_two_or_odd with he | he <;> omega

private theorem path_valid (n : ℕ) : primeSumCount path n = 3 := by
  have heq : (Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun ij => ij.1 < ij.2 ∧ Nat.Prime (path (n+ij.1.val) + path (n+ij.2.val))) =
      Finset.univ.filter (fun ij : Fin 4 × Fin 4 => ij.1.val+1=ij.2.val) := by
    ext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      simp [show n+0=n by omega, adjacent_prime, lag_two, lag_three,
        show n+2=(n+1)+1 by omega, show n+3=(n+2)+1 by omega]
  unfold primeSumCount
  rw [heq]
  decide


private def listed : List ℕ :=
  [0, 1, 2, 4, 5, 3, 8, 6, 11, 7, 10, 12, 9, 19, 22, 14, 15, 16, 13, 18, 21, 40,
   43, 20, 27, 46, 17, 26, 33, 24, 35, 38, 32, 23, 29, 30, 31, 28, 25, 34, 36, 39, 37, 64,
   42, 41, 67, 47, 60, 49, 48, 52, 45, 55, 44, 58, 69, 51, 50, 62, 53, 77, 54, 56, 83, 57,
   66, 74, 65, 61, 102, 70, 71, 79, 78, 59, 68, 63, 72, 95, 86, 81, 76, 73, 75, 82, 106, 87,
   85, 80, 94, 99, 92, 89, 84, 90, 91, 107, 88, 120, 103, 93, 130, 96, 97, 100]

private def value (n : ℕ) : ℕ := listed[n]?.getD 0

private noncomputable def filled (n : ℕ) : ℕ :=
  if n < 103 then value n else path (n-103)

private theorem fill_agree (n : ℕ) (hn : n < 106) : filled n = value n := by
  by_cases h : n < 103
  · simp [filled, h]
  interval_cases n <;> norm_num [filled, value, listed, path]

private theorem filled_large (n : ℕ) (hn : 106 ≤ n) : 130 < filled n := by
  rw [filled, if_neg (by omega)]
  exact future_large _ (by omega)

private theorem value_upper (n : ℕ) (hn : n < 106) : value n ≤ 130 := by
  have h : ∀ i : Fin 106, value i.val ≤ 130 := by decide +kernel
  exact h ⟨n,hn⟩

private theorem filled_valid : admissible filled := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro m n heq
    by_cases hm : m < 106
    · by_cases hn : n < 106
      · have hnu : listed.Nodup := by decide +kernel
        have hm' : m < listed.length := hm
        have hn' : n < listed.length := hn
        rw [fill_agree m hm, fill_agree n hn] at heq
        simp only [value, List.getElem?_eq_getElem hm', List.getElem?_eq_getElem hn',
          Option.getD_some] at heq
        exact congrArg Fin.val (hnu.injective_get
          (a₁ := ⟨m,hm'⟩) (a₂ := ⟨n,hn'⟩) heq)
      have h := value_upper m hm
      have h' := filled_large n (by omega)
      rw [fill_agree m hm] at heq
      omega
    by_cases hn : n < 106
    · have h := value_upper n hn
      have h' := filled_large m (by omega)
      rw [fill_agree n hn] at heq
      omega
    rw [filled, filled, if_neg (by omega : ¬m < 103), if_neg (by omega : ¬n < 103)] at heq
    have := path_mono.injective heq
    omega
  · intro n
    by_cases h : 103 ≤ n
    · have hf (i : Fin 4) : filled (n+i.val) = path ((n-103)+i.val) := by
        rw [filled, if_neg (by omega)]
        congr 1
        omega
      simpa only [primeSumCount, hf] using path_valid (n-103)
    · have hf (i : Fin 4) : filled (n+i.val) = value (n+i.val) :=
        fill_agree _ (by omega)
      have hp : primeSumCount value n = 3 := by
        interval_cases n <;> decide +kernel
      simpa only [primeSumCount, hf] using hp


end A329454Prefix

namespace A329454Prefix

open OMA.S_oeis_a329454

/-- Prefix closure gives a global lexicographic minimum as soon as one infinite admissible
sequence exists. Each finite initial segment is drawn from a genuine infinite extension. -/
private theorem exists_least :
    ∃ a : ℕ → ℕ, admissible a ∧
      (∀ b : ℕ → ℕ, admissible b → ∀ n : ℕ,
        (∀ i < n, a i = b i) → a n ≤ b n) := by
  classical
  let Good := {a : ℕ → ℕ // admissible a}
  let option (f : Good) (n m : ℕ) :=
    ∃ g : Good, (∀ i < n, g.val i = f.val i) ∧ g.val n = m
  have available (f : Good) (n : ℕ) : ∃ m, option f n m :=
    ⟨f.val n, f, fun _ _ => rfl, rfl⟩
  let step (f : Good) (n : ℕ) : Good := (Nat.find_spec (available f n)).choose
  have step_correct (f : Good) (n : ℕ) :
      (∀ i < n, (step f n).val i = f.val i) ∧
        (step f n).val n = Nat.find (available f n) :=
    (Nat.find_spec (available f n)).choose_spec
  let stage : ℕ → Good := Nat.rec ⟨filled, filled_valid⟩ (fun n f => step f n)
  let a (n : ℕ) := (stage (n+1)).val n
  have stable (i d : ℕ) : (stage (i+1+d)).val i = a i := by
    induction d with
    | zero => rfl
    | succ d ih =>
      change (step (stage (i+1+d)) (i+1+d)).val i = a i
      exact ((step_correct _ _).1 i (by omega)).trans ih
  have agree (i n : ℕ) (h : i < n) : (stage n).val i = a i := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
    exact stable i d
  refine ⟨a, ⟨(stage 1).property.1, ?_, ?_⟩, ?_⟩
  · intro i j heq
    let N := max i j + 1
    exact (stage N).property.2.1
      ((agree i N (by dsimp [N]; omega)).trans
        (heq.trans (agree j N (by dsimp [N]; omega)).symm))
  · intro n
    have h (i : Fin 4) : (stage (n+4)).val (n+i.val) = a (n+i.val) :=
      agree (n+i.val) (n+4) (by have := i.isLt; omega)
    simpa only [primeSumCount, h] using (stage (n+4)).property.2.2 n
  · intro b hb n hbefore
    change (step (stage n) n).val n ≤ b n
    rw [(step_correct _ _).2]
    apply Nat.find_min'
    exact ⟨⟨b,hb⟩, fun i hi => (hbefore i hi).symm.trans (agree i n hi).symm, rfl⟩

end A329454Prefix

namespace OMA.R_oeis_a329454_R2

open OMA.S_oeis_a329454

/-- Extension (the greedy step never stalls): along the least admissible sequence, an unused
value `m` that completes the window `a (n-3), a (n-2), a (n-1), m` with exactly three prime
pair sums is the value at position `n` of some admissible sequence with the same prefix. -/
def H1 : Prop := ∀ a : ℕ → ℕ, admissible a →
  (∀ b : ℕ → ℕ, admissible b → ∀ n : ℕ, (∀ i < n, a i = b i) → a n ≤ b n) →
  ∀ n m : ℕ, 3 ≤ n → (∀ i < n, a i ≠ m) →
    primeSumCount (fun i => if i = n then m else a i) (n-3) = 3 →
    ∃ b : ℕ → ℕ, admissible b ∧ (∀ i < n, a i = b i) ∧ b n = m

/-- Local recurrence: a value missing from the least admissible sequence completes the
window ending at position `n` with exactly three prime pair sums for arbitrarily large `n`. -/
def H2 : Prop := ∀ a : ℕ → ℕ, admissible a →
  (∀ b : ℕ → ℕ, admissible b → ∀ n : ℕ, (∀ i < n, a i = b i) → a n ≤ b n) →
  ∀ m : ℕ, (∀ i, a i ≠ m) → ∀ N : ℕ, ∃ n, N ≤ n ∧
    primeSumCount (fun i => if i = n then m else a i) (n-3) = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329454.main := by
  intro hext hrec
  obtain ⟨a, ha, hleast⟩ := A329454Prefix.exists_least
  refine ⟨a, ha, hleast, ?_⟩
  intro m
  by_contra hne
  push_neg at hne
  -- every position with a valid window for `m` carries a value at most `m`
  have small : ∀ N : ℕ, ∃ n, N ≤ n ∧ a n ≤ m := by
    intro N
    obtain ⟨n, hn, hw⟩ := hrec a ha hleast m hne (N+3)
    obtain ⟨b, hb, hagree, hbm⟩ :=
      hext a ha hleast n m (by omega) (fun i _ => hne i) hw
    exact ⟨n, by omega, hbm ▸ hleast b hb n hagree⟩
  -- but injectivity allows only finitely many such positions
  have hfin : {n : ℕ | a n ≤ m}.Finite := by
    apply Set.Finite.of_finite_image (f := a)
    · exact (Set.finite_Iic m).subset (by rintro _ ⟨n, hn, rfl⟩; exact hn)
    · exact fun x _ y _ h => ha.2.1 h
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨n, hn, hle⟩ := small (B+1)
  have := hB hle
  omega

/-- Conversely, the root implies both steps: once the least sequence is surjective, H2 is
vacuous, and H1 is witnessed by `a` itself, since a minimal admissible sequence is unique. -/
theorem converse_H2 (root : type_of% @OMA.S_oeis_a329454.main) : H2 := by
  obtain ⟨a, ha, hleast, hsurj⟩ := root
  intro b hb hmin m hm
  have eq (n : ℕ) : a n = b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      exact le_antisymm (hleast b hb n ih) (hmin a ha n (fun i hi => (ih i hi).symm))
  obtain ⟨i, hi⟩ := hsurj m
  exact absurd (by rw [← eq i]; exact hi) (hm i)

end OMA.R_oeis_a329454_R2
