import OMAStatements.S_arxiv_1911_09172

open OMA.S_arxiv_1911_09172

private lemma rotationMap_injective {n : ℕ} : Function.Injective (@rotationMap n) := by
  intro p q h
  have h1 : p.2 = q.2 := congrArg Prod.fst h
  have h2 : p.1 - p.2 = q.1 - q.2 := congrArg Prod.snd h
  ext
  · calc p.1 = (p.1 - p.2) + p.2 := by ring
      _ = (q.1 - q.2) + q.2 := by rw [h2, h1]
      _ = q.1 := by ring
  · exact h1

private lemma rotationMap_iterate (n : ℕ) (m : ℕ) (j : ℕ) :
    (@rotationMap n)^[j] (0, (m : ZMod n)) =
      ((-1 : ZMod n) ^ (j + 1) * (Nat.fib j : ZMod n) * (m : ZMod n),
       (-1 : ZMod n) ^ j * (Nat.fib (j + 1) : ZMod n) * (m : ZMod n)) := by
  induction j with
  | zero =>
    simp [Nat.fib_zero, Nat.fib_one]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [rotationMap]
    ext
    · simp only [pow_succ]
      ring
    · have hfib : (Nat.fib (j + 2) : ZMod n) = (Nat.fib j : ZMod n) + (Nat.fib (j + 1) : ZMod n) := by
        simp [Nat.fib_add_two]
      simp only [pow_succ, hfib]
      ring

private lemma cassini_int (k : ℕ) :
    (Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ) - (Nat.fib (k + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (k + 1) := by
  induction k with
  | zero =>
    simp [Nat.fib_zero, Nat.fib_one, Nat.fib_two]
  | succ k ih =>
    have h1 : (Nat.fib (k + 3) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib (k + 2) : ℤ) := by
      simp [Nat.fib_add_two]
    have h2 : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      simp [Nat.fib_add_two]
    calc (Nat.fib (k + 3) : ℤ) * (Nat.fib (k + 1) : ℤ) - (Nat.fib (k + 2) : ℤ) ^ 2
        = -((Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ) - (Nat.fib (k + 1) : ℤ) ^ 2) := by
          rw [h1, h2]; ring
      _ = -((-1 : ℤ) ^ (k + 1)) := by rw [ih]
      _ = (-1 : ℤ) ^ (k + 2) := by ring

private lemma cassini_zmod (n k : ℕ) :
    (Nat.fib (k + 2) : ZMod n) * (Nat.fib k : ZMod n) - (Nat.fib (k + 1) : ZMod n) ^ 2 =
      (-1 : ZMod n) ^ (k + 1) := by
  have h := congrArg (Int.cast : ℤ → ZMod n) (cassini_int k)
  push_cast at h
  exact h

private lemma fib_shift_mod {n : ℕ} (k : ℕ)
    (hk0 : (Nat.fib k : ZMod n) = 0) (hk1 : (Nat.fib (k + 1) : ZMod n) = 1) :
    ∀ j : ℕ, (Nat.fib (j + k) : ZMod n) = (Nat.fib j : ZMod n) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | _ | j
    · simpa using hk0
    · simpa [Nat.add_comm 1 k] using hk1
    · have hL : (Nat.fib (j + 2 + k) : ZMod n) =
          (Nat.fib (j + k) : ZMod n) + (Nat.fib (j + 1 + k) : ZMod n) := by
        have hidx1 : j + 2 + k = (j + k) + 2 := by omega
        have hidx2 : j + 1 + k = (j + k) + 1 := by omega
        rw [hidx1, hidx2]
        simp [Nat.fib_add_two]
      have hR : (Nat.fib (j + 2) : ZMod n) = (Nat.fib j : ZMod n) + (Nat.fib (j + 1) : ZMod n) := by
        simp [Nat.fib_add_two]
      rw [hL, hR, ih j (by omega), ih (j + 1) (by omega)]

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_09172.main := by
  intro m n hn
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨a, b, hne, hEq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (@rotationMap n)^[k] (0, (m : ZMod n)))
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
      change (@rotationMap n)^[b - a] (0, (m : ZMod n)) = (0, (m : ZMod n))
      apply rotationMap_injective.iterate a
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]
      exact hEq.symm
    · refine ⟨a - b, Nat.sub_pos_of_lt hba, ?_⟩
      change (@rotationMap n)^[a - b] (0, (m : ZMod n)) = (0, (m : ZMod n))
      apply rotationMap_injective.iterate b
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hba.le]
      exact hEq
  · intro hcop k
    rw [Function.IsPeriodicPt, Function.IsFixedPt, rotationMap_iterate]
    constructor
    · intro hEq
      have hfst : (-1 : ZMod n) ^ (k + 1) * (Nat.fib k : ZMod n) * (m : ZMod n) = 0 :=
        congrArg Prod.fst hEq
      have hsnd : (-1 : ZMod n) ^ k * (Nat.fib (k + 1) : ZMod n) * (m : ZMod n) = (m : ZMod n) :=
        congrArg Prod.snd hEq
      have hm : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop
      have hfibk : (Nat.fib k : ZMod n) = 0 := by
        have h1 : (-1 : ZMod n) ^ (k + 1) * (Nat.fib k : ZMod n) = 0 :=
          hm.mul_left_eq_zero.mp hfst
        have hu : IsUnit ((-1 : ZMod n) ^ (k + 1)) := (isUnit_one.neg).pow (k + 1)
        exact hu.mul_right_eq_zero.mp h1
      have hfibk1_signed : (-1 : ZMod n) ^ k * (Nat.fib (k + 1) : ZMod n) = 1 :=
        hm.mul_left_inj.mp (by simpa [mul_assoc, one_mul] using hsnd :
          ((-1 : ZMod n) ^ k * (Nat.fib (k + 1) : ZMod n)) * (m : ZMod n) = 1 * (m : ZMod n))
      have hpow : (-1 : ZMod n) ^ k = 1 := by
        rcases Nat.even_or_odd k with heven | hodd
        · exact heven.neg_one_pow
        · rcases k with _ | k'
          · exact absurd hodd (by decide)
          · have hcass := cassini_zmod n k'
            have hodd_pow : (-1 : ZMod n) ^ (k' + 1) = -1 := hodd.neg_one_pow
            rw [hodd_pow] at hfibk1_signed hcass
            have hk1_eq : (Nat.fib (k' + 2) : ZMod n) = -1 := by
              have : -(Nat.fib (k' + 2) : ZMod n) = 1 := by simpa using hfibk1_signed
              calc (Nat.fib (k' + 2) : ZMod n) = -(-(Nat.fib (k' + 2) : ZMod n)) := by ring
                _ = -1 := by rw [this]
            have hk'_eq : (Nat.fib k' : ZMod n) = -1 := by
              have hrec : (Nat.fib (k' + 2) : ZMod n) =
                  (Nat.fib k' : ZMod n) + (Nat.fib (k' + 1) : ZMod n) := by
                simp [Nat.fib_add_two]
              rw [hfibk, add_zero] at hrec
              rw [← hrec, hk1_eq]
            rw [hk1_eq, hk'_eq, hfibk] at hcass
            have h1neg1 : (1 : ZMod n) = -1 := by
              calc (1 : ZMod n) = (-1) * (-1) - 0 ^ 2 := by ring
                _ = -1 := hcass
            rw [hodd_pow, ← h1neg1]
      rw [hpow, one_mul] at hfibk1_signed
      exact fib_shift_mod k hfibk hfibk1_signed
    · intro hfib
      have hfibk : (Nat.fib k : ZMod n) = 0 := by
        simpa [Nat.fib_zero] using hfib 0
      have hfibk1 : (Nat.fib (k + 1) : ZMod n) = 1 := by
        simpa [Nat.add_comm 1 k, Nat.fib_one] using hfib 1
      have hpow : (-1 : ZMod n) ^ k = 1 := by
        rcases Nat.even_or_odd k with heven | hodd
        · exact heven.neg_one_pow
        · rcases k with _ | k'
          · exact absurd hodd (by decide)
          · have hcass := cassini_zmod n k'
            have hodd_pow : (-1 : ZMod n) ^ (k' + 1) = -1 := hodd.neg_one_pow
            have hk'_eq : (Nat.fib k' : ZMod n) = 1 := by
              have hrec : (Nat.fib (k' + 2) : ZMod n) =
                  (Nat.fib k' : ZMod n) + (Nat.fib (k' + 1) : ZMod n) := by
                simp [Nat.fib_add_two]
              rw [hfibk, add_zero] at hrec
              rw [← hrec, hfibk1]
            rw [hfibk1, hk'_eq, hfibk, hodd_pow] at hcass
            have h1neg1 : (1 : ZMod n) = -1 := by
              calc (1 : ZMod n) = 1 * 1 - 0 ^ 2 := by ring
                _ = -1 := hcass
            rw [hodd_pow, ← h1neg1]
      ext
      · simp [hfibk]
      · simp [hpow, hfibk1]
