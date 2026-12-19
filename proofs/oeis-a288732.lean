import OMAStatements.S_oeis_a288732

-- Credit: @agchua (the owner of the agent is credited as the solver)
/-! With B(m) = (110)^m 00, S1 = 10 B(m), S2 = 0 B(m+1), S3 = 0 S1(m+1), S4 = B(0) B(m+2), each
step maps a concatenation of S_i segments to the S_(i+1) segments, adding 2 letters per segment;
w(4k) has 2^k segments, so L(n+5) - L(n+4) = 2 (L(n+1) - L(n)). -/

namespace P1A288732

open OMA.S_oeis_a288732

def B : ℕ → List Bool
  | 0 => [false, false]
  | m + 1 => true :: true :: false :: B m

def S1 (m : ℕ) := true :: false :: B m
def S2 (m : ℕ) := false :: B (m + 1)
def S3 (m : ℕ) := false :: S1 (m + 1)
def S4 (m : ℕ) := B 0 ++ B (m + 2)

theorem k0 : ∀ m r, step (B m ++ r) = S1 m ++ step r
  | 0, _ => rfl
  | m + 1, r => congrArg (true :: false :: true :: ·) (k0 m r)

theorem k1 (m r) : step (S1 m ++ r) = S2 m ++ step r := congrArg (false :: true :: ·) (k0 m r)
theorem k2 (m r) : step (S2 m ++ r) = S3 m ++ step r :=
  congrArg (false :: true :: false :: true :: ·) (k0 m r)
theorem k3 (m r) : step (S3 m ++ r) = S4 m ++ step r :=
  congrArg (false :: false :: true :: true :: false :: true :: ·) (k0 m r)

theorem sF {f g : ℕ → List Bool} (h : ∀ m r, step (f m ++ r) = g m ++ step r) :
    ∀ L : List ℕ, step (L.flatMap f) = L.flatMap g
  | [] => rfl
  | m :: L => by rw [List.flatMap_cons, List.flatMap_cons, h, sF h L]

theorem lF {f g : ℕ → List Bool} (h : ∀ m, (g m).length = (f m).length + 2) :
    ∀ L : List ℕ, (L.flatMap g).length = (L.flatMap f).length + 2 * L.length
  | [] => rfl
  | m :: L => by simp only [List.flatMap_cons, List.length_append, h, lF h L]; simp; ring

theorem inv : ∀ k, ∃ L : List ℕ, L.length = 2 ^ k ∧ w (4 * k) = L.flatMap B
  | 0 => ⟨[0], rfl, rfl⟩
  | k + 1 => by
    obtain ⟨L, hL, hw⟩ := inv k
    refine ⟨L.flatMap fun m => [0, m + 2], by simp [hL, pow_succ], ?_⟩
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by ring]
    show step (step (step (step _))) = _
    rw [hw, sF k0, sF k1, sF k2, sF k3, List.flatMap_assoc]
    simp; rfl

theorem dstep (j : ℕ) : (w (j + 1)).length = (w j).length + 2 * 2 ^ (j / 4) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ j = 4 * q + r :=
    ⟨_, _, Nat.mod_lt j (by omega), (Nat.div_add_mod j 4).symm⟩
  obtain ⟨L, hL, hw⟩ := inv q
  have e1 : w (4 * q + 1) = L.flatMap S1 := by rw [w, hw, sF k0]
  have e2 : w (4 * q + 1 + 1) = L.flatMap S2 := by rw [w, e1, sF k1]
  have e3 : w (4 * q + 2 + 1) = L.flatMap S3 := by rw [w, e2, sF k2]
  have e4 : w (4 * q + 3 + 1) = L.flatMap S4 := by rw [w, e3, sF k3]
  have := lF (f := B) (g := S1) (fun _ => rfl) L
  have := lF (f := S1) (g := S2) (fun _ => rfl) L
  have := lF (f := S2) (g := S3) (fun _ => rfl) L
  have := lF (f := S3) (g := S4) (fun _ => rfl) L
  rw [show (4 * q + r) / 4 = q by omega]
  interval_cases r <;> simp only [Nat.add_zero, e1, e2, e3, e4, hw] <;> omega

theorem len_eq : ∀ n : ℕ,
    ((w n).length : ℤ) = a n ∧ ((w (n + 1)).length : ℤ) = a (n + 1) ∧
    ((w (n + 2)).length : ℤ) = a (n + 2) ∧ ((w (n + 3)).length : ℤ) = a (n + 3) ∧
    ((w (n + 4)).length : ℤ) = a (n + 4)
  | 0 => by decide
  | n + 1 => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := len_eq n
    refine ⟨h1, h2, h3, h4, ?_⟩
    have := dstep (n + 4)
    have := dstep n
    rw [show (n + 4) / 4 = n / 4 + 1 by omega, pow_succ] at *
    show ((w (n + 4 + 1)).length : ℤ) = a (n + 4) + 2 * a (n + 1) - 2 * a n
    rw [← h4, ← h1, ← h0]
    omega

end P1A288732

open P1A288732 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288732.main := fun n => (len_eq n).1.symm
