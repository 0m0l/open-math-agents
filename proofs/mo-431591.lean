import OMAStatements.S_mo_431591

namespace OMA.P_mo_431591

open OMA.S_mo_431591

-- ============================================================================
-- Section 0: Core Helpers for Rings, Fields, Modules, finSum, natSum, wordTwist
-- ============================================================================

private theorem ring_add_zero {R : Type} (rR : RingData R) (a : R) :
    rR.add a rR.zero = a := by
  rw [rR.add_comm, rR.zero_add]

private theorem ring_add_right_neg {R : Type} (rR : RingData R) (a : R) :
    rR.add a (rR.neg a) = rR.zero := by
  rw [rR.add_comm, rR.add_left_neg]

private theorem ring_add_left_cancel {R : Type} (rR : RingData R) {a b c : R}
    (h : rR.add a b = rR.add a c) : b = c := by
  have h1 := congrArg (rR.add (rR.neg a)) h
  rw [← rR.add_assoc, ← rR.add_assoc, rR.add_left_neg, rR.zero_add, rR.zero_add] at h1
  exact h1

private theorem ring_add_right_cancel {R : Type} (rR : RingData R) {a b c : R}
    (h : rR.add a c = rR.add b c) : a = b := by
  rw [rR.add_comm a c, rR.add_comm b c] at h
  exact ring_add_left_cancel rR h

private theorem ring_neg_unique {R : Type} (rR : RingData R) {a b : R}
    (h : rR.add b a = rR.zero) : b = rR.neg a := by
  apply ring_add_right_cancel rR (c := a)
  rw [h, rR.add_left_neg]

private theorem ring_neg_zero {R : Type} (rR : RingData R) :
    rR.neg rR.zero = rR.zero :=
  (ring_neg_unique rR (rR.zero_add rR.zero)).symm

private theorem ring_mul_zero {R : Type} (rR : RingData R) (a : R) :
    rR.mul a rR.zero = rR.zero := by
  have h : rR.add (rR.mul a rR.zero) (rR.mul a rR.zero) = rR.add (rR.mul a rR.zero) rR.zero := by
    rw [← rR.left_distrib, rR.zero_add, ring_add_zero]
  exact ring_add_left_cancel rR h

private theorem ring_zero_mul {R : Type} (rR : RingData R) (a : R) :
    rR.mul rR.zero a = rR.zero := by
  have h : rR.add (rR.mul rR.zero a) (rR.mul rR.zero a) = rR.add (rR.mul rR.zero a) rR.zero := by
    rw [← rR.right_distrib, rR.zero_add, ring_add_zero]
  exact ring_add_left_cancel rR h

private theorem ring_neg_mul {R : Type} (rR : RingData R) (a b : R) :
    rR.mul (rR.neg a) b = rR.neg (rR.mul a b) := by
  apply ring_neg_unique rR
  rw [← rR.right_distrib, rR.add_left_neg, ring_zero_mul]

private theorem field_mul_eq_zero {k : Type} (fk : FieldData k) {a b : k}
    (h : fk.mul a b = fk.zero) : a = fk.zero ∨ b = fk.zero := by
  by_cases ha : a = fk.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (fk.mul (fk.inv a)) h
    rw [← fk.mul_assoc, fk.mul_comm (fk.inv a) a, fk.mul_inv a ha, fk.one_mul,
        ring_mul_zero fk.toRingData] at h1
    exact h1

private theorem mod_add_zero {R M : Type} {rR : RingData R} (mM : RightModData R rR M) (a : M) :
    mM.add a mM.zero = a := by
  rw [mM.add_comm, mM.zero_add]

private theorem mod_add_right_neg {R M : Type} {rR : RingData R} (mM : RightModData R rR M) (a : M) :
    mM.add a (mM.neg a) = mM.zero := by
  rw [mM.add_comm, mM.add_left_neg]

private theorem mod_add_left_cancel {R M : Type} {rR : RingData R} (mM : RightModData R rR M)
    {a b c : M} (h : mM.add a b = mM.add a c) : b = c := by
  have h1 := congrArg (mM.add (mM.neg a)) h
  rw [← mM.add_assoc, ← mM.add_assoc, mM.add_left_neg, mM.zero_add, mM.zero_add] at h1
  exact h1

private theorem mod_eq_of_sub_eq_zero {R M : Type} {rR : RingData R} (mM : RightModData R rR M)
    {a b : M} (h : mM.add a (mM.neg b) = mM.zero) : a = b := by
  have h1 := congrArg (fun z => mM.add z b) h
  rw [mM.add_assoc, mM.add_left_neg, mod_add_zero, mM.zero_add] at h1
  exact h1

private theorem mod_neg_unique {R M : Type} {rR : RingData R} (mM : RightModData R rR M)
    {a b : M} (h : mM.add b a = mM.zero) : b = mM.neg a := by
  apply mod_add_left_cancel mM (a := a)
  rw [mM.add_comm a b, h, mod_add_right_neg]

private theorem mod_smul_zero {R M : Type} {rR : RingData R} (mM : RightModData R rR M) (x : M) :
    mM.smul x rR.zero = mM.zero := by
  have h : mM.add (mM.smul x rR.zero) (mM.smul x rR.zero) = mM.add (mM.smul x rR.zero) mM.zero := by
    rw [← mM.add_smul, rR.zero_add, mod_add_zero]
  exact mod_add_left_cancel mM h

private theorem mod_zero_smul {R M : Type} {rR : RingData R} (mM : RightModData R rR M) (r : R) :
    mM.smul mM.zero r = mM.zero := by
  have h : mM.add (mM.smul mM.zero r) (mM.smul mM.zero r) = mM.add (mM.smul mM.zero r) mM.zero := by
    rw [← mM.smul_add, mM.zero_add, mod_add_zero]
  exact mod_add_left_cancel mM h

private theorem mod_neg_smul {R M : Type} {rR : RingData R} (mM : RightModData R rR M)
    (x : M) (r : R) : mM.smul (mM.neg x) r = mM.neg (mM.smul x r) := by
  apply mod_neg_unique mM
  rw [← mM.smul_add, mM.add_left_neg, mod_zero_smul]

private theorem modHom_map_neg {R M N : Type} {rR : RingData R}
    {mM : RightModData R rR M} {mN : RightModData R rR N}
    (f : RightModHom mM mN) (x : M) : f.fn (mM.neg x) = mN.neg (f.fn x) := by
  apply mod_neg_unique mN
  rw [← f.map_add, mM.add_left_neg, f.map_zero]

private theorem modHom_map_sub {R M N : Type} {rR : RingData R}
    {mM : RightModData R rR M} {mN : RightModData R rR N}
    (f : RightModHom mM mN) (x y : M) :
    f.fn (mM.add x (mM.neg y)) = mN.add (f.fn x) (mN.neg (f.fn y)) := by
  rw [f.map_add, modHom_map_neg]

private theorem modHom_inj_of_ker_zero {R M N : Type} {rR : RingData R}
    {mM : RightModData R rR M} {mN : RightModData R rR N}
    (f : RightModHom mM mN) (hker : ∀ x, f.fn x = mN.zero → x = mM.zero) :
    ∀ x₁ x₂, f.fn x₁ = f.fn x₂ → x₁ = x₂ := by
  intro x₁ x₂ h
  apply mod_eq_of_sub_eq_zero mM
  apply hker
  rw [modHom_map_sub, h, mod_add_right_neg]

-- Module finite sums
private def modFinSum {R M : Type} {rR : RingData R} (mM : RightModData R rR M) :
    {m : Nat} → (Fin m → M) → M
  | 0, _ => mM.zero
  | _ + 1, f => mM.add (f ⟨0, Nat.zero_lt_succ _⟩) (modFinSum mM (fun i => f i.succ))

private theorem modFinSum_zero {R M : Type} {rR : RingData R} (mM : RightModData R rR M) :
    ∀ {m : Nat}, modFinSum mM (fun _ : Fin m => mM.zero) = mM.zero
  | 0 => rfl
  | m + 1 => by simp only [modFinSum, mM.zero_add, modFinSum_zero mM (m := m)]

private theorem modFinSum_add {R M : Type} {rR : RingData R} (mM : RightModData R rR M) :
    ∀ {m : Nat} (f g : Fin m → M),
      modFinSum mM (fun i => mM.add (f i) (g i)) = mM.add (modFinSum mM f) (modFinSum mM g)
  | 0, _, _ => (mM.zero_add mM.zero).symm
  | _ + 1, f, g => by
    simp only [modFinSum]
    rw [modFinSum_add mM (fun i => f i.succ) (fun i => g i.succ)]
    rw [mM.add_assoc, ← mM.add_assoc (g ⟨0, Nat.zero_lt_succ _⟩),
        mM.add_comm (g ⟨0, Nat.zero_lt_succ _⟩), mM.add_assoc (modFinSum mM (fun i => f i.succ)),
        ← mM.add_assoc]

private theorem modFinSum_smul {R M : Type} {rR : RingData R} (mM : RightModData R rR M) :
    ∀ {m : Nat} (f : Fin m → M) (r : R),
      modFinSum mM (fun i => mM.smul (f i) r) = mM.smul (modFinSum mM f) r
  | 0, _, r => (mod_zero_smul mM r).symm
  | _ + 1, f, r => by
    simp only [modFinSum, mM.smul_add, modFinSum_smul mM (fun i => f i.succ) r]

private theorem modFinSum_congr {R M : Type} {rR : RingData R} (mM : RightModData R rR M)
    {m : Nat} {f g : Fin m → M} (h : ∀ i, f i = g i) :
    modFinSum mM f = modFinSum mM g := by
  have heq : f = g := funext h
  rw [heq]

private theorem modHom_map_finSum {R M N : Type} {rR : RingData R}
    {mM : RightModData R rR M} {mN : RightModData R rR N} (φ : RightModHom mM mN) :
    ∀ {m : Nat} (f : Fin m → M), φ.fn (modFinSum mM f) = modFinSum mN (fun i => φ.fn (f i))
  | 0, _ => φ.map_zero
  | _ + 1, f => by
    simp only [modFinSum, φ.map_add, modHom_map_finSum φ (fun i => f i.succ)]

-- Standard basis of finFreeMod
private def stdBasis {R : Type} (rR : RingData R) {m : Nat} (i : Fin m) : Fin m → R :=
  fun j => if j = i then rR.one else rR.zero

private theorem finFreeMod_decomp {R : Type} (rR : RingData R) {m : Nat} (x : Fin m → R) :
    x = modFinSum (finFreeMod rR m) (fun i => (finFreeMod rR m).smul (stdBasis rR i) (x i)) := by
  funext j
  have heval : ∀ {k : Nat} (f : Fin k → Fin m → R),
      (modFinSum (finFreeMod rR m) f) j = finSum rR (fun i => f i j) := by
    intro k f
    induction k with
    | zero => rfl
    | succ k ih => simp only [modFinSum, finSum]; exact congrArg (rR.add _) (ih _)
  rw [heval]
  have hsingle : ∀ {k : Nat} (j₀ : Fin k) (g : Fin k → R),
      (∀ i, i ≠ j₀ → g i = rR.zero) → finSum rR g = g j₀ := by
    intro k j₀ g hg
    induction k with
    | zero => exact Fin.elim0 j₀
    | succ k ih =>
      cases j₀ using Fin.cases with
      | zero =>
        simp only [finSum]
        have hz : finSum rR (fun i : Fin k => g i.succ) = rR.zero := by
          have h1 : (fun i : Fin k => g i.succ) = fun _ => rR.zero :=
            funext (fun i => hg i.succ (Fin.succ_ne_zero i))
          rw [h1]
          clear ih hg h1 g
          induction k with
          | zero => rfl
          | succ k ihk => simp only [finSum, rR.zero_add, ihk]
        rw [hz, ring_add_zero]
        exact congrArg g (Fin.ext rfl)
      | succ j' =>
        simp only [finSum]
        rw [hg ⟨0, Nat.zero_lt_succ _⟩ (Fin.succ_ne_zero j').symm, rR.zero_add]
        exact ih j' (fun i => g i.succ) (fun i hi => hg i.succ (fun h => hi (Fin.succ_inj.mp h)))
  change x j = finSum rR (fun i => rR.mul (stdBasis rR i j) (x i))
  rw [hsingle j (fun i => rR.mul (stdBasis rR i j) (x i))]
  · simp only [stdBasis, ↓reduceIte, rR.one_mul]
  · intro i hi
    have hne : j ≠ i := hi.symm
    simp only [stdBasis, hne, ↓reduceIte, ring_zero_mul]

private theorem finFreeMod_isProjective {R : Type} (rR : RingData R) (m : Nat) :
    IsProjective rR (finFreeMod rR m) := by
  intro A B mA mB π hπ f
  let lift : Fin m → A := fun i => Classical.choose (hπ (f.fn (stdBasis rR i)))
  have hlift : ∀ i, π.fn (lift i) = f.fn (stdBasis rR i) :=
    fun i => Classical.choose_spec (hπ (f.fn (stdBasis rR i)))
  let g : RightModHom (finFreeMod rR m) mA := {
    fn := fun x => modFinSum mA (fun i => mA.smul (lift i) (x i))
    map_zero := by
      change modFinSum mA (fun i => mA.smul (lift i) rR.zero) = mA.zero
      rw [modFinSum_congr mA (fun i => mod_smul_zero mA (lift i)), modFinSum_zero]
    map_add := fun a b => by
      change modFinSum mA (fun i => mA.smul (lift i) (rR.add (a i) (b i))) = _
      rw [modFinSum_congr mA (fun i => mA.add_smul (lift i) (a i) (b i)), modFinSum_add]
    map_smul := fun x r => by
      rw [← modFinSum_smul]
      exact modFinSum_congr mA (fun i => mA.smul_mul (lift i) (x i) r)
  }
  refine ⟨g, fun x => ?_⟩
  change π.fn (modFinSum mA (fun i => mA.smul (lift i) (x i))) = f.fn x
  rw [modHom_map_finSum]
  have h1 : modFinSum mB (fun i => π.fn (mA.smul (lift i) (x i))) =
      modFinSum mB (fun i => f.fn ((finFreeMod rR m).smul (stdBasis rR i) (x i))) :=
    modFinSum_congr mB (fun i => by rw [π.map_smul, hlift i, f.map_smul])
  rw [h1, ← modHom_map_finSum, ← finFreeMod_decomp]

-- finSum helpers
private theorem finSum_zero {R : Type} (rR : RingData R) :
    ∀ {m : Nat}, finSum rR (fun _ : Fin m => rR.zero) = rR.zero
  | 0 => rfl
  | m + 1 => by simp only [finSum, rR.zero_add, finSum_zero rR (m := m)]

private theorem finSum_congr {R : Type} (rR : RingData R) {m : Nat} {f g : Fin m → R}
    (h : ∀ i, f i = g i) : finSum rR f = finSum rR g := by
  have heq : f = g := funext h
  rw [heq]

private theorem finSum_add {R : Type} (rR : RingData R) :
    ∀ {m : Nat} (f g : Fin m → R),
      finSum rR (fun i => rR.add (f i) (g i)) = rR.add (finSum rR f) (finSum rR g)
  | 0, _, _ => (rR.zero_add rR.zero).symm
  | _ + 1, f, g => by
    simp only [finSum]
    rw [finSum_add rR (fun i => f i.succ) (fun i => g i.succ)]
    rw [rR.add_assoc, ← rR.add_assoc (g ⟨0, Nat.zero_lt_succ _⟩),
        rR.add_comm (g ⟨0, Nat.zero_lt_succ _⟩), rR.add_assoc (finSum rR (fun i => f i.succ)),
        ← rR.add_assoc]

private theorem finSum_mul_right {R : Type} (rR : RingData R) :
    ∀ {m : Nat} (f : Fin m → R) (r : R),
      finSum rR (fun i => rR.mul (f i) r) = rR.mul (finSum rR f) r
  | 0, _, r => (ring_zero_mul rR r).symm
  | _ + 1, f, r => by
    simp only [finSum, rR.right_distrib, finSum_mul_right rR (fun i => f i.succ) r]

private theorem finSum_single {R : Type} (rR : RingData R) :
    ∀ {m : Nat} (i₀ : Fin m) (f : Fin m → R),
      (∀ i, i ≠ i₀ → f i = rR.zero) → finSum rR f = f i₀
  | 0, i₀, _, _ => Fin.elim0 i₀
  | _ + 1, i₀, f, hf => by
    cases i₀ using Fin.cases with
    | zero =>
      simp only [finSum]
      have htail : finSum rR (fun i => f i.succ) = rR.zero := by
        rw [finSum_congr rR (fun i => hf i.succ (Fin.succ_ne_zero i)), finSum_zero]
      rw [htail, ring_add_zero]
      exact congrArg f (Fin.ext rfl)
    | succ j =>
      simp only [finSum]
      rw [hf ⟨0, Nat.zero_lt_succ _⟩ (Fin.succ_ne_zero j).symm, rR.zero_add]
      exact finSum_single rR j (fun i => f i.succ)
        (fun i hi => hf i.succ (fun h => hi (Fin.succ_inj.mp h)))

-- natSum helpers
private theorem natSum_zero {R : Type} (rR : RingData R) :
    ∀ k, natSum rR k (fun _ => rR.zero) = rR.zero
  | 0 => rfl
  | k + 1 => by simp only [natSum, natSum_zero rR k, rR.zero_add]

private theorem natSum_congr {R : Type} (rR : RingData R) :
    ∀ k {f g : Nat → R}, (∀ i, i < k → f i = g i) → natSum rR k f = natSum rR k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [natSum]
    rw [natSum_congr rR k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem natSum_add {R : Type} (rR : RingData R) :
    ∀ k (f g : Nat → R),
      natSum rR k (fun i => rR.add (f i) (g i)) = rR.add (natSum rR k f) (natSum rR k g)
  | 0, _, _ => (rR.zero_add rR.zero).symm
  | k + 1, f, g => by
    simp only [natSum]
    rw [natSum_add rR k f g]
    rw [rR.add_assoc, ← rR.add_assoc (natSum rR k g), rR.add_comm (natSum rR k g) (f k),
        rR.add_assoc (f k), ← rR.add_assoc]

private theorem natSum_mul_left {R : Type} (rR : RingData R) :
    ∀ k (a : R) (f : Nat → R),
      natSum rR k (fun i => rR.mul a (f i)) = rR.mul a (natSum rR k f)
  | 0, a, _ => (ring_mul_zero rR a).symm
  | k + 1, a, f => by
    simp only [natSum, natSum_mul_left rR k a f, rR.left_distrib]

private theorem natSum_mul_right {R : Type} (rR : RingData R) :
    ∀ k (f : Nat → R) (a : R),
      natSum rR k (fun i => rR.mul (f i) a) = rR.mul (natSum rR k f) a
  | 0, _, a => (ring_zero_mul rR a).symm
  | k + 1, f, a => by
    simp only [natSum, natSum_mul_right rR k f a, rR.right_distrib]

private theorem natSum_single {R : Type} (rR : RingData R) :
    ∀ (n k : Nat) (f : Nat → R), k < n → (∀ i, i < n → i ≠ k → f i = rR.zero) →
      natSum rR n f = f k
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, f, hk, hf => by
    simp only [natSum]
    by_cases hkn : k = n
    · subst hkn
      have h1 : natSum rR k f = rR.zero := by
        rw [natSum_congr rR k (fun i hi => hf i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), natSum_zero]
      rw [h1, rR.zero_add]
    · have hklt : k < n := by omega
      rw [hf n (Nat.lt_succ_self n) (Ne.symm hkn), ring_add_zero]
      exact natSum_single rR n k f hklt (fun i hi hne => hf i (Nat.lt_succ_of_lt hi) hne)

private theorem natSum_tri_swap {R : Type} (rR : RingData R) :
    ∀ (L : Nat) (F : Nat → Nat → R),
      natSum rR (L + 1) (fun k => natSum rR (k + 1) (fun j => F j k)) =
        natSum rR (L + 1) (fun j => natSum rR (L - j + 1) (fun m => F j (j + m)))
  | 0, F => by simp only [natSum, Nat.sub_zero, Nat.add_zero, rR.zero_add]
  | L + 1, F => by
    have hsplit : natSum rR (L + 2) (fun k => natSum rR (k + 1) (fun j => F j k)) =
        rR.add (natSum rR (L + 1) (fun k => natSum rR (k + 1) (fun j => F j k)))
          (natSum rR (L + 2) (fun j => F j (L + 1))) := rfl
    rw [hsplit, natSum_tri_swap rR L F]
    have hR : natSum rR (L + 2) (fun j => natSum rR (L + 1 - j + 1) (fun m => F j (j + m))) =
        rR.add (natSum rR (L + 1) (fun j => natSum rR (L + 1 - j + 1) (fun m => F j (j + m))))
          (F (L + 1) (L + 1)) := by
      simp only [natSum, Nat.sub_self, Nat.add_zero, rR.zero_add]
    rw [hR]
    have hstep : natSum rR (L + 1) (fun j => natSum rR (L + 1 - j + 1) (fun m => F j (j + m))) =
        rR.add (natSum rR (L + 1) (fun j => natSum rR (L - j + 1) (fun m => F j (j + m))))
          (natSum rR (L + 1) (fun j => F j (L + 1))) := by
      rw [← natSum_add]
      apply natSum_congr
      intro j hj
      have h1 : L + 1 - j = (L - j) + 1 := by omega
      rw [h1]
      simp only [natSum]
      have h2 : j + (L - j + 1) = L + 1 := by omega
      rw [h2]
    rw [hstep, rR.add_assoc]
    rfl

-- wordTwist helpers
private theorem wordTwist_append {R : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingHom rR rR) :
    ∀ (u v : List (Fin n)) (r : R),
      wordTwist σ (u ++ v) r = wordTwist σ v (wordTwist σ u r)
  | [], _, _ => rfl
  | i :: rest, v, r => wordTwist_append σ rest v ((σ i).fn r)

private theorem wordTwist_zero {R : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingHom rR rR) : ∀ (w : List (Fin n)), wordTwist σ w rR.zero = rR.zero
  | [] => rfl
  | i :: rest => by simp only [wordTwist, (σ i).map_zero, wordTwist_zero σ rest]

private theorem wordTwist_one {R : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingHom rR rR) : ∀ (w : List (Fin n)), wordTwist σ w rR.one = rR.one
  | [] => rfl
  | i :: rest => by simp only [wordTwist, (σ i).map_one, wordTwist_one σ rest]

private theorem wordTwist_add {R : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingHom rR rR) :
    ∀ (w : List (Fin n)) (a b : R),
      wordTwist σ w (rR.add a b) = rR.add (wordTwist σ w a) (wordTwist σ w b)
  | [], _, _ => rfl
  | i :: rest, a, b => by simp only [wordTwist, (σ i).map_add, wordTwist_add σ rest]

private theorem wordTwist_mul {R : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingHom rR rR) :
    ∀ (w : List (Fin n)) (a b : R),
      wordTwist σ w (rR.mul a b) = rR.mul (wordTwist σ w a) (wordTwist σ w b)
  | [], _, _ => rfl
  | i :: rest, a, b => by simp only [wordTwist, (σ i).map_mul, wordTwist_mul σ rest]

private theorem wordTwist_natSum {R : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingHom rR rR) (w : List (Fin n)) :
    ∀ k (f : Nat → R), wordTwist σ w (natSum rR k f) = natSum rR k (fun i => wordTwist σ w (f i))
  | 0, _ => wordTwist_zero σ w
  | k + 1, f => by simp only [natSum, wordTwist_add, wordTwist_natSum σ w k f]

private def wordTwistInv {R : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingAut rR) : List (Fin n) → R → R
  | [], r => r
  | i :: rest, r => (σ i).invHom.fn (wordTwistInv σ rest r)

private theorem wordTwist_right_inv {R : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingAut rR) :
    ∀ (w : List (Fin n)) (r : R),
      wordTwist (fun i => (σ i).toHom) w (wordTwistInv σ w r) = r
  | [], _ => rfl
  | i :: rest, r => by
    simp only [wordTwist, wordTwistInv, (σ i).right_inv, wordTwist_right_inv σ rest r]

private theorem wordTwist_left_inv {R : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingAut rR) :
    ∀ (w : List (Fin n)) (r : R),
      wordTwistInv σ w (wordTwist (fun i => (σ i).toHom) w r) = r
  | [], _ => rfl
  | i :: rest, r => by
    simp only [wordTwist, wordTwistInv, wordTwist_left_inv σ rest, (σ i).left_inv]

-- ============================================================================
-- Section 1: Part 1 — Existence & Universal Property of Twisted Tensor Algebras
-- ============================================================================

private theorem twistedElem_ext {R : Type} {rR : RingData R} {n : Nat}
    {x y : TwistedElem rR n} (h : ∀ w, x.1 w = y.1 w) : x = y :=
  Subtype.ext (funext h)

private theorem list_take_drop_append {α : Type} (w : List α) {j k : Nat} (hjk : j ≤ k) :
    (w.take k).drop j ++ w.drop k = w.drop j := by
  induction w generalizing j k with
  | nil => simp only [List.take_nil, List.drop_nil, List.append_nil]
  | cons a rest ih =>
    cases k with
    | zero =>
      have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
      subst hj; rfl
    | succ k' =>
      cases j with
      | zero => simp only [List.drop_zero, List.take_append_drop]
      | succ j' =>
        simp only [List.take_succ_cons, List.drop_succ_cons]
        exact ih (Nat.le_of_succ_le_succ hjk)

private theorem list_take_take_of_le {α : Type} (w : List α) {j k : Nat} (hjk : j ≤ k) :
    (w.take k).take j = w.take j := by
  rw [List.take_take, Nat.min_eq_left hjk]

private theorem list_drop_take_eq {α : Type} (w : List α) (j m : Nat) :
    (w.drop j).take m = (w.take (j + m)).drop j := by
  induction w generalizing j with
  | nil => simp only [List.take_nil, List.drop_nil]
  | cons a rest ih =>
    cases j with
    | zero => simp only [List.drop_zero, Nat.zero_add]
    | succ j' =>
      simp only [List.drop_succ_cons, Nat.succ_add, List.take_succ_cons]
      exact ih j'

private def twistedRing {R : Type} (rR : RingData R) (n : Nat)
    (σ : Fin n → RingHom rR rR) : RingData (TwistedElem rR n) where
  zero := ⟨fun _ => rR.zero, ⟨0, fun _ _ => rfl⟩⟩
  one := ⟨fun w => match w with | [] => rR.one | _ :: _ => rR.zero,
    ⟨0, fun w hw => by cases w with | nil => exact absurd hw (Nat.not_lt_zero 0) | cons _ _ => rfl⟩⟩
  add := fun f g => ⟨fun w => rR.add (f.1 w) (g.1 w), by
    rcases f.2 with ⟨Nf, hNf⟩
    rcases g.2 with ⟨Ng, hNg⟩
    refine ⟨Nf + Ng, fun w hw => ?_⟩
    dsimp only
    rw [hNf w (by omega), hNg w (by omega), rR.zero_add]⟩
  neg := fun f => ⟨fun w => rR.neg (f.1 w), by
    rcases f.2 with ⟨Nf, hNf⟩
    refine ⟨Nf, fun w hw => ?_⟩
    dsimp only
    rw [hNf w hw, ring_neg_zero]⟩
  mul := fun f g => ⟨twistedMulFn rR σ f.1 g.1, by
    rcases f.2 with ⟨Nf, hNf⟩
    rcases g.2 with ⟨Ng, hNg⟩
    refine ⟨Nf + Ng, fun w hw => ?_⟩
    change natSum rR (w.length + 1) _ = rR.zero
    rw [natSum_congr rR (w.length + 1) (g := fun _ => rR.zero), natSum_zero]
    intro k hk
    by_cases hkf : Nf < k
    · have hlen : (w.take k).length = k := List.length_take_of_le (Nat.le_of_lt_succ hk)
      rw [hNf (w.take k) (by omega), wordTwist_zero, ring_zero_mul]
    · have hlen : (w.drop k).length = w.length - k := List.length_drop
      rw [hNg (w.drop k) (by omega), ring_mul_zero]⟩
  add_assoc := fun a b c => twistedElem_ext (fun w => rR.add_assoc (a.1 w) (b.1 w) (c.1 w))
  add_comm := fun a b => twistedElem_ext (fun w => rR.add_comm (a.1 w) (b.1 w))
  zero_add := fun a => twistedElem_ext (fun w => rR.zero_add (a.1 w))
  add_left_neg := fun a => twistedElem_ext (fun w => rR.add_left_neg (a.1 w))
  mul_assoc := fun f g h => twistedElem_ext (fun w => by
    change twistedMulFn rR σ (twistedMulFn rR σ f.1 g.1) h.1 w =
      twistedMulFn rR σ f.1 (twistedMulFn rR σ g.1 h.1) w
    simp only [twistedMulFn]
    have hL : natSum rR (w.length + 1) (fun k =>
        rR.mul (wordTwist σ (w.drop k) (natSum rR ((w.take k).length + 1) (fun j =>
          rR.mul (wordTwist σ ((w.take k).drop j) (f.1 ((w.take k).take j))) (g.1 ((w.take k).drop j)))))
          (h.1 (w.drop k))) =
        natSum rR (w.length + 1) (fun k =>
          natSum rR (k + 1) (fun j =>
            rR.mul (wordTwist σ (w.drop j) (f.1 (w.take j)))
              (rR.mul (wordTwist σ (w.drop k) (g.1 ((w.take k).drop j))) (h.1 (w.drop k))))) := by
      apply natSum_congr
      intro k hk
      have hlen : (w.take k).length = k := List.length_take_of_le (Nat.le_of_lt_succ hk)
      rw [hlen, wordTwist_natSum, ← natSum_mul_right]
      apply natSum_congr
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ hj
      rw [wordTwist_mul, ← wordTwist_append, list_take_drop_append w hjk,
          list_take_take_of_le w hjk, rR.mul_assoc]
    rw [hL, natSum_tri_swap]
    apply natSum_congr
    intro j hj
    have hlen : (w.drop j).length = w.length - j := List.length_drop
    rw [hlen, ← natSum_mul_left]
    apply natSum_congr
    intro m hm
    rw [list_drop_take_eq w j m, List.drop_drop])
  one_mul := fun f => twistedElem_ext (fun w => by
    change natSum rR (w.length + 1) _ = f.1 w
    rw [natSum_single rR (w.length + 1) 0 _ (Nat.zero_lt_succ _)]
    · simp only [List.take_zero, List.drop_zero, wordTwist_one, rR.one_mul]
    · intro k _ hk0
      cases hk_take : w.take k with
      | nil =>
        have hlen : (w.take k).length = 0 := by rw [hk_take]; rfl
        have hlen2 : (w.take k).length = k := List.length_take_of_le (by omega)
        omega
      | cons _ _ => simp only [wordTwist_zero, ring_zero_mul])
  mul_one := fun f => twistedElem_ext (fun w => by
    change natSum rR (w.length + 1) _ = f.1 w
    rw [natSum_single rR (w.length + 1) w.length _ (Nat.lt_succ_self _)]
    · simp only [List.take_length, List.drop_length, wordTwist, rR.mul_one]
    · intro k hk hne
      cases hk_drop : w.drop k with
      | nil =>
        have hlen : (w.drop k).length = 0 := by rw [hk_drop]; rfl
        have hlen2 : (w.drop k).length = w.length - k := List.length_drop
        omega
      | cons _ _ => exact ring_mul_zero rR _)
  left_distrib := fun a b c => twistedElem_ext (fun w => by
    change natSum rR (w.length + 1) _ = rR.add (natSum rR (w.length + 1) _) (natSum rR (w.length + 1) _)
    rw [← natSum_add]
    exact natSum_congr rR _ (fun k _ => rR.left_distrib _ _ _))
  right_distrib := fun a b c => twistedElem_ext (fun w => by
    change natSum rR (w.length + 1) _ = rR.add (natSum rR (w.length + 1) _) (natSum rR (w.length + 1) _)
    rw [← natSum_add]
    exact natSum_congr rR _ (fun k _ => by rw [wordTwist_add, rR.right_distrib]))

private theorem twistedRing_isSpec {R : Type} (rR : RingData R) (n : Nat)
    (σ : Fin n → RingHom rR rR) :
    IsTwistedTensorRing rR σ (twistedRing rR n σ) :=
  ⟨fun _ => rfl, ⟨rfl, fun w hw => by cases w with | nil => exact absurd rfl hw | cons _ _ => rfl⟩,
   fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem twistedRing_unique {R : Type} {rR : RingData R} {n : Nat}
    {σ : Fin n → RingHom rR rR} {rT : RingData (TwistedElem rR n)}
    (hspec : IsTwistedTensorRing rR σ rT) :
    rT = twistedRing rR n σ := by
  have hzero : rT.zero = (twistedRing rR n σ).zero := twistedElem_ext hspec.1
  have hone : rT.one = (twistedRing rR n σ).one := twistedElem_ext (fun w => by
    cases w with
    | nil => exact hspec.2.1.1
    | cons a rest => exact hspec.2.1.2 (a :: rest) (List.cons_ne_nil a rest))
  have hadd : rT.add = (twistedRing rR n σ).add :=
    funext (fun f => funext (fun g => twistedElem_ext (hspec.2.2.1 f g)))
  have hneg : rT.neg = (twistedRing rR n σ).neg :=
    funext (fun f => by
      have h1 : (twistedRing rR n σ).add (rT.neg f) f = (twistedRing rR n σ).zero := by
        rw [← hadd, ← hzero]; exact rT.add_left_neg f
      exact ring_neg_unique (twistedRing rR n σ) h1)
  have hmul : rT.mul = (twistedRing rR n σ).mul :=
    funext (fun f => funext (fun g => twistedElem_ext (hspec.2.2.2 f g)))
  cases rT
  congr

private def twistedScalarHom {R : Type} (rR : RingData R) (n : Nat)
    (σ : Fin n → RingHom rR rR) : RingHom rR (twistedRing rR n σ) where
  fn := twistedScalar rR n
  map_zero := twistedElem_ext (fun w => by cases w <;> rfl)
  map_one := twistedElem_ext (fun w => by cases w <;> rfl)
  map_add := fun a b => twistedElem_ext (fun w => by
    cases w with
    | nil => rfl
    | cons _ _ => exact (rR.zero_add rR.zero).symm)
  map_mul := fun a b => twistedElem_ext (fun w => by
    cases w with
    | nil =>
      change rR.mul a b = rR.add rR.zero (rR.mul a b)
      exact (rR.zero_add _).symm
    | cons i rest =>
      change rR.zero = natSum rR ((i :: rest).length + 1) _
      rw [natSum_congr rR _ (g := fun _ => rR.zero), natSum_zero]
      intro k _
      cases k with
      | zero => exact ring_mul_zero rR _
      | succ _ => simp only [List.take_succ_cons, twistedScalar, wordTwist_zero, ring_zero_mul])

-- Words of fixed length & universal property
private def allWordsOfLen (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | d + 1 => (List.finRange n).flatMap (fun i => (allWordsOfLen n d).map (fun w => i :: w))

private theorem mem_allWordsOfLen (n : Nat) :
    ∀ (d : Nat) (w : List (Fin n)), w ∈ allWordsOfLen n d ↔ w.length = d
  | 0, w => by
    simp only [allWordsOfLen, List.mem_singleton]
    exact ⟨fun h => by rw [h]; rfl, fun h => List.eq_nil_of_length_eq_zero h⟩
  | d + 1, w => by
    simp only [allWordsOfLen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨i, _, v, hv, rfl⟩
      simp only [List.length_cons, (mem_allWordsOfLen n d v).mp hv]
    · intro hlen
      cases w with
      | nil => exact absurd hlen (Nat.succ_ne_zero d).symm
      | cons i rest =>
        refine ⟨i, List.mem_finRange i, rest, (mem_allWordsOfLen n d rest).mpr (Nat.succ.inj hlen), rfl⟩

private theorem list_nodup_append {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ a, a ∈ l₁ → a ∈ l₂ → False) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h₂
  | cons a rest ih =>
    rcases List.pairwise_cons.mp h₁ with ⟨ha, hrest⟩
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih hrest (fun x hx₁ hx₂ => hdisj x (List.mem_cons_of_mem a hx₁) hx₂)⟩
    rcases List.mem_append.mp hb with hb₁ | hb₂
    · exact ha b hb₁
    · intro heq; subst heq; exact hdisj a (List.mem_cons_self ..) hb₂

private theorem list_nodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: rest, h => by
    rcases List.pairwise_cons.mp h with ⟨ha, hrest⟩
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, list_nodup_map hinj hrest⟩
    rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
    intro heq
    exact ha x hx (hinj a x heq)

private theorem allWordsOfLen_nodup (n : Nat) : ∀ d, (allWordsOfLen n d).Nodup
  | 0 => List.pairwise_singleton _ _
  | d + 1 => by
    have haux : ∀ (L : List (Fin n)), L.Nodup →
        (L.flatMap (fun i => (allWordsOfLen n d).map (fun w => i :: w))).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.Pairwise.nil
      | cons i rest ih =>
        rcases List.pairwise_cons.mp hL with ⟨hi, hrest⟩
        simp only [List.flatMap_cons]
        apply list_nodup_append
        · exact list_nodup_map (fun _ _ h => (List.cons.inj h).2) (allWordsOfLen_nodup n d)
        · exact ih hrest
        · intro w hw₁ hw₂
          rcases List.mem_map.mp hw₁ with ⟨v₁, _, rfl⟩
          rcases List.mem_flatMap.mp hw₂ with ⟨j, hj, hwj⟩
          rcases List.mem_map.mp hwj with ⟨v₂, _, h2⟩
          exact hi j hj (List.cons.inj h2).1.symm
    exact haux (List.finRange n) (List.nodup_finRange n)

private def ringListSum {S : Type} (rS : RingData S) : List S → S
  | [] => rS.zero
  | a :: rest => rS.add a (ringListSum rS rest)

private theorem ringListSum_zero {S : Type} (rS : RingData S) :
    ∀ {α : Type} (L : List α), ringListSum rS (L.map (fun _ => rS.zero)) = rS.zero
  | _, [] => rfl
  | _, _ :: rest => by simp only [List.map_cons, ringListSum, rS.zero_add, ringListSum_zero rS rest]

private theorem ringListSum_add {S : Type} (rS : RingData S) :
    ∀ {α : Type} (L : List α) (f g : α → S),
      ringListSum rS (L.map (fun a => rS.add (f a) (g a))) =
        rS.add (ringListSum rS (L.map f)) (ringListSum rS (L.map g))
  | _, [], _, _ => (rS.zero_add rS.zero).symm
  | _, a :: rest, f, g => by
    simp only [List.map_cons, ringListSum, ringListSum_add rS rest f g]
    rw [rS.add_assoc, ← rS.add_assoc (g a), rS.add_comm (g a),
        rS.add_assoc (ringListSum rS (rest.map f)), ← rS.add_assoc]

private theorem ringListSum_mul_left {S : Type} (rS : RingData S) (c : S) :
    ∀ {α : Type} (L : List α) (f : α → S),
      ringListSum rS (L.map (fun a => rS.mul c (f a))) = rS.mul c (ringListSum rS (L.map f))
  | _, [], _ => (ring_mul_zero rS c).symm
  | _, a :: rest, f => by
    simp only [List.map_cons, ringListSum, rS.left_distrib, ringListSum_mul_left rS c rest f]

private theorem ringListSum_mul_right {S : Type} (rS : RingData S) (c : S) :
    ∀ {α : Type} (L : List α) (f : α → S),
      ringListSum rS (L.map (fun a => rS.mul (f a) c)) = rS.mul (ringListSum rS (L.map f)) c
  | _, [], _ => (ring_zero_mul rS c).symm
  | _, a :: rest, f => by
    simp only [List.map_cons, ringListSum, rS.right_distrib, ringListSum_mul_right rS c rest f]

private theorem ringListSum_append {S : Type} (rS : RingData S) :
    ∀ (L₁ L₂ : List S), ringListSum rS (L₁ ++ L₂) = rS.add (ringListSum rS L₁) (ringListSum rS L₂)
  | [], L₂ => (rS.zero_add _).symm
  | a :: rest, L₂ => by simp only [List.cons_append, ringListSum, ringListSum_append rS rest L₂, rS.add_assoc]

private theorem ringListSum_flatMap {S : Type} (rS : RingData S) {α β : Type} :
    ∀ (L : List α) (g : α → List β) (f : β → S),
      ringListSum rS ((L.flatMap g).map f) =
        ringListSum rS (L.map (fun a => ringListSum rS ((g a).map f)))
  | [], _, _ => rfl
  | a :: rest, g, f => by
    simp only [List.flatMap_cons, List.map_append, ringListSum_append, List.map_cons, ringListSum,
        ringListSum_flatMap rS rest g f]

private theorem ringListSum_single {S : Type} (rS : RingData S) {α : Type} :
    ∀ (L : List α) (a₀ : α) (f : α → S),
      L.Nodup → a₀ ∈ L → (∀ a ∈ L, a ≠ a₀ → f a = rS.zero) →
      ringListSum rS (L.map f) = f a₀
  | [], _, _, _, hm, _ => nomatch hm
  | a :: rest, a₀, f, hnd, hm, hf => by
    simp only [List.map_cons, ringListSum]
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_rest⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · have hz : rest.map f = rest.map (fun _ => rS.zero) :=
        List.map_congr_left (fun b hb => hf b (List.Mem.tail _ hb) (fun h => hnotmem (h ▸ hb)))
      rw [hz, ringListSum_zero, ring_add_zero]
    · have hne : a ≠ a₀ := fun h => hnotmem (h ▸ hm')
      rw [hf a (List.Mem.head _) hne, rS.zero_add]
      exact ringListSum_single rS rest a₀ f hnd_rest hm' (fun b hb => hf b (List.Mem.tail _ hb))

private theorem ringListSum_allWords_append {S : Type} (rS : RingData S) (n : Nat) :
    ∀ (d₁ d₂ : Nat) (f : List (Fin n) → S),
      ringListSum rS ((allWordsOfLen n (d₁ + d₂)).map f) =
        ringListSum rS ((allWordsOfLen n d₁).map (fun u =>
          ringListSum rS ((allWordsOfLen n d₂).map (fun v => f (u ++ v)))))
  | 0, d₂, f => by
    simp only [Nat.zero_add, allWordsOfLen, List.map_cons, List.map_nil, ringListSum, ring_add_zero,
        List.nil_append]
  | d₁ + 1, d₂, f => by
    have h1 : d₁ + 1 + d₂ = (d₁ + d₂) + 1 := by omega
    rw [h1]
    simp only [allWordsOfLen, ringListSum_flatMap, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    have hstep := ringListSum_allWords_append rS n d₁ d₂ (fun w => f (i :: w))
    simpa only [List.map_map, Function.comp_def, List.cons_append] using hstep

private def evalWord {S : Type} (rS : RingData S) {n : Nat} (s : Fin n → S) : List (Fin n) → S
  | [] => rS.one
  | i :: rest => rS.mul (s i) (evalWord rS s rest)

private theorem evalWord_append {S : Type} (rS : RingData S) {n : Nat} (s : Fin n → S) :
    ∀ (u v : List (Fin n)), evalWord rS s (u ++ v) = rS.mul (evalWord rS s u) (evalWord rS s v)
  | [], v => (rS.one_mul (evalWord rS s v)).symm
  | i :: rest, v => by
    simp only [List.cons_append, evalWord, evalWord_append rS s rest v, rS.mul_assoc]

private theorem evalWord_comm {R S : Type} {rR : RingData R} {rS : RingData S} {n : Nat}
    {σ : Fin n → RingHom rR rR} (f : RingHom rR rS) (s : Fin n → S)
    (hcomm : ∀ r i, rS.mul (f.fn r) (s i) = rS.mul (s i) (f.fn ((σ i).fn r))) :
    ∀ (w : List (Fin n)) (r : R),
      rS.mul (f.fn r) (evalWord rS s w) = rS.mul (evalWord rS s w) (f.fn (wordTwist σ w r))
  | [], r => by simp only [evalWord, wordTwist, rS.mul_one, rS.one_mul]
  | i :: rest, r => by
    simp only [evalWord, wordTwist]
    rw [← rS.mul_assoc, hcomm r i, rS.mul_assoc, evalWord_comm f s hcomm rest ((σ i).fn r),
        ← rS.mul_assoc]

private theorem ringHom_map_ringListSum {A B : Type} {rA : RingData A} {rB : RingData B}
    (F : RingHom rA rB) :
    ∀ (L : List A), F.fn (ringListSum rA L) = ringListSum rB (L.map F.fn)
  | [] => F.map_zero
  | a :: rest => by simp only [ringListSum, List.map_cons, F.map_add, ringHom_map_ringListSum F rest]

private theorem ringHom_map_natSum {A B : Type} {rA : RingData A} {rB : RingData B}
    (F : RingHom rA rB) :
    ∀ (k : Nat) (g : Nat → A), F.fn (natSum rA k g) = natSum rB k (fun d => F.fn (g d))
  | 0, _ => F.map_zero
  | k + 1, g => by simp only [natSum, F.map_add, ringHom_map_natSum F k g]

private theorem eval_deg_invar {R S : Type} {rR : RingData R} {rS : RingData S} {n : Nat}
    (f : RingHom rR rS) (s : Fin n → S) (x : TwistedElem rR n)
    {N₁ N₂ : Nat} (hN₁ : ∀ w, N₁ < w.length → x.1 w = rR.zero)
    (hN₂ : ∀ w, N₂ < w.length → x.1 w = rR.zero) :
    natSum rS (N₁ + 1) (fun d =>
      ringListSum rS ((allWordsOfLen n d).map (fun w => rS.mul (evalWord rS s w) (f.fn (x.1 w))))) =
    natSum rS (N₂ + 1) (fun d =>
      ringListSum rS ((allWordsOfLen n d).map (fun w => rS.mul (evalWord rS s w) (f.fn (x.1 w))))) := by
  have hle : ∀ {A B : Nat}, A ≤ B → (∀ w, A < w.length → x.1 w = rR.zero) →
      natSum rS (A + 1) (fun d =>
        ringListSum rS ((allWordsOfLen n d).map (fun w => rS.mul (evalWord rS s w) (f.fn (x.1 w))))) =
      natSum rS (B + 1) (fun d =>
        ringListSum rS ((allWordsOfLen n d).map (fun w => rS.mul (evalWord rS s w) (f.fn (x.1 w))))) := by
    intro A B hAB hA
    induction B with
    | zero =>
      have hA0 : A = 0 := Nat.eq_zero_of_le_zero hAB
      subst hA0; rfl
    | succ B' ih =>
      by_cases hEq : A = B' + 1
      · subst hEq; rfl
      · have hAB' : A ≤ B' := by omega
        rw [ih hAB']
        change _ = rS.add _ (ringListSum rS _)
        have hz : (allWordsOfLen n (B' + 1)).map (fun w => rS.mul (evalWord rS s w) (f.fn (x.1 w))) =
            (allWordsOfLen n (B' + 1)).map (fun _ => rS.zero) := by
          apply List.map_congr_left
          intro w hw
          have hlen := (mem_allWordsOfLen n (B' + 1) w).mp hw
          rw [hA w (by omega), f.map_zero, ring_mul_zero]
        rw [hz, ringListSum_zero, ring_add_zero]
  by_cases h : N₁ ≤ N₂
  · exact hle h hN₁
  · exact (hle (Nat.le_of_not_le h) hN₂).symm

private theorem twistedElem_decomp {R : Type} (rR : RingData R) (n : Nat)
    (σ : Fin n → RingHom rR rR) (x : TwistedElem rR n)
    {N : Nat} (hN : ∀ w, N < w.length → x.1 w = rR.zero) :
    x = natSum (twistedRing rR n σ) (N + 1) (fun d =>
      ringListSum (twistedRing rR n σ) ((allWordsOfLen n d).map (fun w =>
        (twistedRing rR n σ).mul (evalWord (twistedRing rR n σ) (twistedGen rR) w)
          (twistedScalar rR n (x.1 w))))) := by
  have hevalWord_coeff : ∀ (w v : List (Fin n)),
      (evalWord (twistedRing rR n σ) (twistedGen rR) w).1 v =
        if v = w then rR.one else rR.zero := by
    intro w
    induction w with
    | nil =>
      intro v
      cases v with
      | nil => rfl
      | cons _ _ => rfl
    | cons i rest ih =>
      intro v
      change natSum rR (v.length + 1) _ = _
      cases v with
      | nil =>
        simp only [List.length_nil, natSum, List.take_zero, List.drop_zero, twistedGen,
            wordTwist_zero, ring_zero_mul, rR.zero_add, reduceCtorEq, ↓reduceIte]
      | cons j vrest =>
        rw [natSum_single rR ((j :: vrest).length + 1) 1 _ (by simp)]
        · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
              twistedGen, ih vrest]
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte, wordTwist_one, rR.one_mul, List.cons.injEq, true_and]
          · have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
            simp only [hne, ↓reduceIte, wordTwist_zero, ring_zero_mul, List.cons.injEq, hji,
                false_and]
        · intro k _ hk1
          cases k with
          | zero => simp only [List.take_zero, twistedGen, wordTwist_zero, ring_zero_mul]
          | succ k' =>
            cases k' with
            | zero => exact absurd rfl hk1
            | succ k'' =>
              cases vrest with
              | nil =>
                have hlen : (j :: ([] : List (Fin n))).length = 1 := rfl
                omega
              | cons _ _ =>
                simp only [List.take_succ_cons, twistedGen, wordTwist_zero, ring_zero_mul]
  have hmul_scalar : ∀ (w v : List (Fin n)) (r : R),
      ((twistedRing rR n σ).mul (evalWord (twistedRing rR n σ) (twistedGen rR) w)
        (twistedScalar rR n r)).1 v = if v = w then r else rR.zero := by
    intro w v r
    change natSum rR (v.length + 1) _ = _
    rw [natSum_single rR (v.length + 1) v.length _ (Nat.lt_succ_self _)]
    · simp only [List.take_length, List.drop_length, wordTwist, twistedScalar, hevalWord_coeff w v]
      split
      · exact rR.one_mul r
      · exact ring_zero_mul rR r
    · intro k hk hne
      cases hk_drop : v.drop k with
      | nil =>
        have h1 : (v.drop k).length = 0 := by rw [hk_drop]; rfl
        have h2 : (v.drop k).length = v.length - k := List.length_drop
        omega
      | cons _ _ => exact ring_mul_zero rR _
  have hnatSum_coeff : ∀ (k : Nat) (g : Nat → TwistedElem rR n) (v : List (Fin n)),
      (natSum (twistedRing rR n σ) k g).1 v = natSum rR k (fun d => (g d).1 v) := by
    intro k g v
    induction k with
    | zero => rfl
    | succ k ih => simp only [natSum]; exact congrArg (fun z => rR.add z ((g k).1 v)) ih
  have hlistSum_coeff : ∀ (L : List (TwistedElem rR n)) (v : List (Fin n)),
      (ringListSum (twistedRing rR n σ) L).1 v = ringListSum rR (L.map (fun t => t.1 v)) := by
    intro L v
    induction L with
    | nil => rfl
    | cons a rest ih => simp only [ringListSum, List.map_cons]; exact congrArg (rR.add (a.1 v)) ih
  apply twistedElem_ext
  intro v
  rw [hnatSum_coeff]
  by_cases hv : N < v.length
  · rw [hN v hv]
    symm
    rw [natSum_congr rR (N + 1) (g := fun _ => rR.zero), natSum_zero]
    intro d hd
    rw [hlistSum_coeff, List.map_map]
    have hz : (allWordsOfLen n d).map (fun w =>
        ((twistedRing rR n σ).mul (evalWord (twistedRing rR n σ) (twistedGen rR) w)
          (twistedScalar rR n (x.1 w))).1 v) = (allWordsOfLen n d).map (fun _ => rR.zero) := by
      apply List.map_congr_left
      intro w hw
      rw [hmul_scalar]
      have hne : v ≠ w := by
        intro heq; subst heq
        have := (mem_allWordsOfLen n d v).mp hw; omega
      simp only [hne, ↓reduceIte]
    simpa only [Function.comp_def] using (congrArg (ringListSum rR) hz).trans (ringListSum_zero rR _)
  · symm
    rw [natSum_single rR (N + 1) v.length _ (by omega)]
    · rw [hlistSum_coeff, List.map_map]
      have hsingle := ringListSum_single rR (allWordsOfLen n v.length) v
        (fun w => ((twistedRing rR n σ).mul (evalWord (twistedRing rR n σ) (twistedGen rR) w)
          (twistedScalar rR n (x.1 w))).1 v)
        (allWordsOfLen_nodup n v.length) ((mem_allWordsOfLen n v.length v).mpr rfl)
        (fun w _ hne => by rw [hmul_scalar]; simp only [hne.symm, ↓reduceIte])
      rw [hmul_scalar] at hsingle
      simp only [↓reduceIte] at hsingle
      exact hsingle
    · intro d _ hne
      rw [hlistSum_coeff, List.map_map]
      have hz : (allWordsOfLen n d).map (fun w =>
          ((twistedRing rR n σ).mul (evalWord (twistedRing rR n σ) (twistedGen rR) w)
            (twistedScalar rR n (x.1 w))).1 v) = (allWordsOfLen n d).map (fun _ => rR.zero) := by
        apply List.map_congr_left
        intro w hw
        rw [hmul_scalar]
        have hvw : v ≠ w := by
          intro heq; subst heq; exact hne ((mem_allWordsOfLen n d v).mp hw).symm
        simp only [hvw, ↓reduceIte]
      simpa only [Function.comp_def] using (congrArg (ringListSum rR) hz).trans (ringListSum_zero rR _)

private theorem part1 (R : Type) (rR : RingData R) (n : Nat) (σ : Fin n → RingHom rR rR) :
    ∃ rT : RingData (TwistedElem rR n),
      IsTwistedTensorRing rR σ rT ∧
      (∃ ιR : RingHom rR rT,
        (∀ r, ιR.fn r = twistedScalar rR n r) ∧
        (∀ r (i : Fin n),
          rT.mul (ιR.fn r) (twistedGen rR i) =
            rT.mul (twistedGen rR i) (ιR.fn ((σ i).fn r))) ∧
        (∀ (S : Type) (rS : RingData S) (f : RingHom rR rS) (s : Fin n → S),
          (∀ r i, rS.mul (f.fn r) (s i) = rS.mul (s i) (f.fn ((σ i).fn r))) →
          ∃ F : RingHom rT rS,
            (∀ r, F.fn (ιR.fn r) = f.fn r) ∧
            (∀ i, F.fn (twistedGen rR i) = s i) ∧
            (∀ F' : RingHom rT rS,
              (∀ r, F'.fn (ιR.fn r) = f.fn r) →
              (∀ i, F'.fn (twistedGen rR i) = s i) →
              ∀ x, F'.fn x = F.fn x))) := by
  let rT := twistedRing rR n σ
  let ιR := twistedScalarHom rR n σ
  refine ⟨rT, twistedRing_isSpec rR n σ, ιR, fun _ => rfl, ?_, ?_⟩
  · -- r · e_i = e_i · σ_i(r)
    intro r i
    apply twistedElem_ext
    intro w
    cases w with
    | nil =>
      change rR.add rR.zero (rR.mul r rR.zero) = rR.add rR.zero (rR.mul rR.zero ((σ i).fn r))
      rw [ring_mul_zero, ring_zero_mul]
    | cons j rest =>
      cases rest with
      | nil =>
        change rR.add (rR.add rR.zero (rR.mul (wordTwist σ [j] r) (if j.1 = i.1 then rR.one else rR.zero)))
            (rR.mul (wordTwist σ [] rR.zero) rR.zero) =
          rR.add (rR.add rR.zero (rR.mul (wordTwist σ [j] rR.zero) rR.zero))
            (rR.mul (wordTwist σ [] (if j.1 = i.1 then rR.one else rR.zero)) ((σ i).fn r))
        simp only [wordTwist, ring_mul_zero, rR.zero_add, ring_add_zero]
        by_cases hji : j.1 = i.1
        · have heq : j = i := Fin.ext hji
          subst heq
          simp only [↓reduceIte, rR.mul_one, rR.one_mul]
        · simp only [hji, ↓reduceIte, ring_mul_zero, ring_zero_mul]
      | cons a b =>
        change natSum rR ((j :: a :: b).length + 1) _ = natSum rR ((j :: a :: b).length + 1) _
        have hL : natSum rR ((j :: a :: b).length + 1) (fun k =>
            rR.mul (wordTwist σ ((j :: a :: b).drop k) ((twistedScalar rR n r).1 ((j :: a :: b).take k)))
              ((twistedGen rR i).1 ((j :: a :: b).drop k))) = rR.zero := by
          rw [natSum_congr rR _ (g := fun _ => rR.zero), natSum_zero]
          intro k _
          cases k with
          | zero => exact ring_mul_zero rR _
          | succ _ => simp only [List.take_succ_cons, twistedScalar, wordTwist_zero, ring_zero_mul]
        have hR : natSum rR ((j :: a :: b).length + 1) (fun k =>
            rR.mul (wordTwist σ ((j :: a :: b).drop k) ((twistedGen rR i).1 ((j :: a :: b).take k)))
              ((twistedScalar rR n ((σ i).fn r)).1 ((j :: a :: b).drop k))) = rR.zero := by
          rw [natSum_congr rR _ (g := fun _ => rR.zero), natSum_zero]
          intro k hk
          cases hk_drop : (j :: a :: b).drop k with
          | nil =>
            have h1 : ((j :: a :: b).drop k).length = 0 := by rw [hk_drop]; rfl
            have h2 : ((j :: a :: b).drop k).length = (j :: a :: b).length - k := List.length_drop
            have hk_eq : k = (j :: a :: b).length := by omega
            subst hk_eq
            simp only [List.take_length, twistedGen, wordTwist_zero, ring_zero_mul]
          | cons _ _ => exact ring_mul_zero rR _
        exact hL.trans hR.symm
  · -- Universal property
    intro S rS f s hcomm
    let Ffn : TwistedElem rR n → S := fun x =>
      let N := Classical.choose x.2
      natSum rS (N + 1) (fun d =>
        ringListSum rS ((allWordsOfLen n d).map (fun w => rS.mul (evalWord rS s w) (f.fn (x.1 w)))))
    have hFfn_eq : ∀ (x : TwistedElem rR n) (N : Nat),
        (∀ w, N < w.length → x.1 w = rR.zero) →
        Ffn x = natSum rS (N + 1) (fun d =>
          ringListSum rS ((allWordsOfLen n d).map (fun w => rS.mul (evalWord rS s w) (f.fn (x.1 w))))) :=
      fun x N hN => eval_deg_invar f s x (Classical.choose_spec x.2) hN
    let F : RingHom rT rS := {
      fn := Ffn
      map_zero := by
        rw [hFfn_eq rT.zero 0 (fun _ _ => rfl)]
        simp only [natSum, allWordsOfLen, List.map_cons, List.map_nil, ringListSum,
            rS.zero_add, ring_add_zero]
        change rS.mul (evalWord rS s []) (f.fn rR.zero) = rS.zero
        rw [f.map_zero, ring_mul_zero]
      map_one := by
        rw [hFfn_eq rT.one 0 (fun w hw => by cases w with | nil => exact absurd hw (Nat.not_lt_zero 0) | cons _ _ => rfl)]
        simp only [natSum, allWordsOfLen, List.map_cons, List.map_nil, ringListSum,
            rS.zero_add, ring_add_zero, evalWord]
        change rS.mul rS.one (f.fn rR.one) = rS.one
        rw [f.map_one, rS.one_mul]
      map_add := fun x y => by
        rcases x.2 with ⟨Nx, hNx⟩
        rcases y.2 with ⟨Ny, hNy⟩
        let N := Nx + Ny
        have hNx' : ∀ w, N < w.length → x.1 w = rR.zero := fun w hw => hNx w (by omega)
        have hNy' : ∀ w, N < w.length → y.1 w = rR.zero := fun w hw => hNy w (by omega)
        have hNxy : ∀ w, N < w.length → (rT.add x y).1 w = rR.zero :=
          fun w hw => by change rR.add (x.1 w) (y.1 w) = rR.zero; rw [hNx' w hw, hNy' w hw, rR.zero_add]
        rw [hFfn_eq (rT.add x y) N hNxy, hFfn_eq x N hNx', hFfn_eq y N hNy', ← natSum_add]
        apply natSum_congr
        intro d _
        rw [← ringListSum_add]
        congr 1
        apply List.map_congr_left
        intro w _
        change rS.mul (evalWord rS s w) (f.fn (rR.add (x.1 w) (y.1 w))) = _
        rw [f.map_add, rS.left_distrib]
      map_mul := fun x y => by
        rcases x.2 with ⟨Nx, hNx⟩
        rcases y.2 with ⟨Ny, hNy⟩
        have hNxy : ∀ w, Nx + Ny < w.length → (rT.mul x y).1 w = rR.zero := by
          intro w hw
          change natSum rR (w.length + 1) _ = rR.zero
          rw [natSum_congr rR _ (g := fun _ => rR.zero), natSum_zero]
          intro k hk
          by_cases hkf : Nx < k
          · have hlen : (w.take k).length = k := List.length_take_of_le (Nat.le_of_lt_succ hk)
            rw [hNx (w.take k) (by omega), wordTwist_zero, ring_zero_mul]
          · have hlen : (w.drop k).length = w.length - k := List.length_drop
            rw [hNy (w.drop k) (by omega), ring_mul_zero]
        rw [hFfn_eq (rT.mul x y) (Nx + Ny) hNxy, hFfn_eq x Nx hNx, hFfn_eq y Ny hNy]
        -- Expand LHS by degrees d = d1 + d2
        have hL : natSum rS (Nx + Ny + 1) (fun d =>
            ringListSum rS ((allWordsOfLen n d).map (fun w => rS.mul (evalWord rS s w) (f.fn ((rT.mul x y).1 w))))) =
            natSum rS (Nx + Ny + 1) (fun d =>
              natSum rS (d + 1) (fun d₁ =>
                rS.mul (ringListSum rS ((allWordsOfLen n d₁).map (fun u => rS.mul (evalWord rS s u) (f.fn (x.1 u)))))
                  (ringListSum rS ((allWordsOfLen n (d - d₁)).map (fun v => rS.mul (evalWord rS s v) (f.fn (y.1 v))))))) := by
          apply natSum_congr
          intro d _
          have hterm : (allWordsOfLen n d).map (fun w => rS.mul (evalWord rS s w) (f.fn ((rT.mul x y).1 w))) =
              (allWordsOfLen n d).map (fun w =>
                natSum rS (d + 1) (fun d₁ =>
                  rS.mul (evalWord rS s w)
                    (rS.mul (f.fn (wordTwist σ (w.drop d₁) (x.1 (w.take d₁)))) (f.fn (y.1 (w.drop d₁)))))) := by
            apply List.map_congr_left
            intro w hw
            have hlen := (mem_allWordsOfLen n d w).mp hw
            change rS.mul (evalWord rS s w) (f.fn (natSum rR (w.length + 1) _)) = _
            rw [hlen, ringHom_map_natSum, ← natSum_mul_left]
            apply natSum_congr
            intro d₁ _
            rw [f.map_mul]
          rw [hterm]
          -- Swap ringListSum and natSum
          have hswap : ∀ (L : List (List (Fin n))) (K : Nat) (G : List (Fin n) → Nat → S),
              ringListSum rS (L.map (fun w => natSum rS K (G w))) =
                natSum rS K (fun k => ringListSum rS (L.map (fun w => G w k))) := by
            intro L K G
            induction K with
            | zero => exact ringListSum_zero rS L
            | succ K ih => simp only [natSum, ringListSum_add, ih]
          rw [hswap]
          apply natSum_congr
          intro d₁ hd₁
          have hd_eq : d = d₁ + (d - d₁) := by omega
          have hrew : ringListSum rS ((allWordsOfLen n d).map (fun w =>
              rS.mul (evalWord rS s w)
                (rS.mul (f.fn (wordTwist σ (w.drop d₁) (x.1 (w.take d₁)))) (f.fn (y.1 (w.drop d₁)))))) =
              ringListSum rS ((allWordsOfLen n (d₁ + (d - d₁))).map (fun w =>
              rS.mul (evalWord rS s w)
                (rS.mul (f.fn (wordTwist σ (w.drop d₁) (x.1 (w.take d₁)))) (f.fn (y.1 (w.drop d₁)))))) := by
            rw [← hd_eq]
          rw [hrew, ringListSum_allWords_append rS n d₁ (d - d₁)]
          rw [← ringListSum_mul_right]
          congr 1
          apply List.map_congr_left
          intro u hu
          have hulen := (mem_allWordsOfLen n d₁ u).mp hu
          rw [← ringListSum_mul_left]
          congr 1
          apply List.map_congr_left
          intro v _
          have htake : (u ++ v).take d₁ = u := by rw [← hulen, List.take_left]
          have hdrop : (u ++ v).drop d₁ = v := by rw [← hulen, List.drop_left]
          rw [htake, hdrop, evalWord_append, rS.mul_assoc, ← rS.mul_assoc (evalWord rS s v),
              ← evalWord_comm f s hcomm v (x.1 u), rS.mul_assoc (f.fn (x.1 u)), ← rS.mul_assoc]
        rw [hL, natSum_tri_swap]
        -- Simplify RHS: natSum (Nx + 1) A * natSum (Ny + 1) B
        let A : Nat → S := fun d₁ =>
          ringListSum rS ((allWordsOfLen n d₁).map (fun u => rS.mul (evalWord rS s u) (f.fn (x.1 u))))
        let B : Nat → S := fun d₂ =>
          ringListSum rS ((allWordsOfLen n d₂).map (fun v => rS.mul (evalWord rS s v) (f.fn (y.1 v))))
        have hA0 : ∀ d₁, Nx < d₁ → A d₁ = rS.zero := by
          intro d₁ hd₁
          have hz : (allWordsOfLen n d₁).map (fun u => rS.mul (evalWord rS s u) (f.fn (x.1 u))) =
              (allWordsOfLen n d₁).map (fun _ => rS.zero) := by
            apply List.map_congr_left
            intro u hu
            rw [hNx u (by rw [(mem_allWordsOfLen n d₁ u).mp hu]; exact hd₁), f.map_zero, ring_mul_zero]
          exact (congrArg (ringListSum rS) hz).trans (ringListSum_zero rS _)
        have hB0 : ∀ d₂, Ny < d₂ → B d₂ = rS.zero := by
          intro d₂ hd₂
          have hz : (allWordsOfLen n d₂).map (fun v => rS.mul (evalWord rS s v) (f.fn (y.1 v))) =
              (allWordsOfLen n d₂).map (fun _ => rS.zero) := by
            apply List.map_congr_left
            intro v hv
            rw [hNy v (by rw [(mem_allWordsOfLen n d₂ v).mp hv]; exact hd₂), f.map_zero, ring_mul_zero]
          exact (congrArg (ringListSum rS) hz).trans (ringListSum_zero rS _)
        change natSum rS (Nx + Ny + 1) (fun d₁ => natSum rS (Nx + Ny - d₁ + 1) (fun m =>
            rS.mul (A d₁) (B ((d₁ + m) - d₁)))) =
          rS.mul (natSum rS (Nx + 1) A) (natSum rS (Ny + 1) B)
        have hstep1 : natSum rS (Nx + Ny + 1) (fun d₁ => natSum rS (Nx + Ny - d₁ + 1) (fun m =>
            rS.mul (A d₁) (B ((d₁ + m) - d₁)))) =
            natSum rS (Nx + 1) (fun d₁ => rS.mul (A d₁) (natSum rS (Ny + 1) B)) := by
          have htrunc : ∀ K, natSum rS (Nx + 1 + K) (fun d₁ => natSum rS (Nx + Ny - d₁ + 1) (fun m =>
              rS.mul (A d₁) (B ((d₁ + m) - d₁)))) =
              natSum rS (Nx + 1) (fun d₁ => natSum rS (Nx + Ny - d₁ + 1) (fun m =>
                rS.mul (A d₁) (B ((d₁ + m) - d₁)))) := by
            intro K
            induction K with
            | zero => rfl
            | succ K ih =>
              change rS.add (natSum rS (Nx + 1 + K) _) _ = _
              rw [ih]
              have hz : natSum rS (Nx + Ny - (Nx + 1 + K) + 1) (fun m =>
                  rS.mul (A (Nx + 1 + K)) (B ((Nx + 1 + K + m) - (Nx + 1 + K)))) = rS.zero := by
                rw [natSum_congr rS _ (g := fun _ => rS.zero), natSum_zero]
                intro m _
                rw [hA0 (Nx + 1 + K) (by omega), ring_zero_mul]
              change rS.add _ (natSum rS (Nx + Ny - (Nx + 1 + K) + 1) (fun m =>
                  rS.mul (A (Nx + 1 + K)) (B ((Nx + 1 + K + m) - (Nx + 1 + K))))) = _
              rw [hz, ring_add_zero]
          have hNxNy : Nx + Ny + 1 = Nx + 1 + Ny := by omega
          rw [hNxNy, htrunc Ny]
          apply natSum_congr
          intro d₁ hd₁
          rw [natSum_mul_left]
          congr 1
          have hsub : ∀ m, (d₁ + m) - d₁ = m := fun m => Nat.add_sub_cancel_left d₁ m
          rw [natSum_congr rS _ (g := B) (fun m _ => congrArg B (hsub m))]
          have hlen : Nx + Ny - d₁ + 1 = Ny + 1 + (Nx - d₁) := by omega
          rw [hlen]
          have htruncB : ∀ K, natSum rS (Ny + 1 + K) B = natSum rS (Ny + 1) B := by
            intro K
            induction K with
            | zero => rfl
            | succ K ih =>
              change rS.add (natSum rS (Ny + 1 + K) B) (B (Ny + 1 + K)) = _
              rw [ih, hB0 (Ny + 1 + K) (by omega), ring_add_zero]
          exact htruncB (Nx - d₁)
        rw [hstep1, natSum_mul_right]
    }
    refine ⟨F, ?_, ?_, ?_⟩
    · intro r
      change Ffn (twistedScalar rR n r) = f.fn r
      rw [hFfn_eq (twistedScalar rR n r) 0 (fun w hw => by cases w with | nil => exact absurd hw (Nat.not_lt_zero 0) | cons _ _ => rfl)]
      simp only [natSum, allWordsOfLen, List.map_cons, List.map_nil, ringListSum,
          rS.zero_add, ring_add_zero, evalWord, twistedScalar, rS.one_mul]
    · intro i
      change Ffn (twistedGen rR i) = s i
      rw [hFfn_eq (twistedGen rR i) 1 (fun w hw => by
        cases w with
        | nil => rfl
        | cons _ rest => cases rest with | nil => exact absurd hw (Nat.lt_irrefl 1) | cons _ _ => rfl)]
      simp only [natSum, allWordsOfLen, List.map_cons, List.map_nil, ringListSum,
          rS.zero_add, twistedGen, f.map_zero, ring_mul_zero]
      have hsingle := ringListSum_single rS (allWordsOfLen n 1) [i]
        (fun w => rS.mul (evalWord rS s w) (f.fn ((twistedGen rR i).1 w)))
        (allWordsOfLen_nodup n 1) ((mem_allWordsOfLen n 1 [i]).mpr rfl)
        (fun w hw hne => by
          have hlen := (mem_allWordsOfLen n 1 w).mp hw
          cases w with
          | nil => exact absurd hlen (Nat.succ_ne_zero 0).symm
          | cons j rest =>
            cases rest with
            | nil =>
              have hji : j.1 ≠ i.1 := fun h => hne (by rw [Fin.ext h])
              simp only [twistedGen, hji, ↓reduceIte, f.map_zero, ring_mul_zero]
            | cons _ _ => exact absurd hlen (by simp))
      change ringListSum rS ((allWordsOfLen n 1).map (fun w => rS.mul (evalWord rS s w) (f.fn ((twistedGen rR i).1 w)))) = s i
      rw [hsingle]
      simp only [evalWord, twistedGen, ↓reduceIte, f.map_one, rS.mul_one]
    · intro F' hF'r hF'i x
      have hF'_word : ∀ w, F'.fn (evalWord rT (twistedGen rR) w) = evalWord rS s w := by
        intro w
        induction w with
        | nil => exact F'.map_one
        | cons i rest ih => simp only [evalWord, F'.map_mul, hF'i i, ih]
      rcases x.2 with ⟨N, hN⟩
      have hdecomp := twistedElem_decomp rR n σ x hN
      have h1 := congrArg F'.fn hdecomp
      rw [ringHom_map_natSum] at h1
      change F'.fn x = Ffn x
      rw [h1, hFfn_eq x N hN]
      apply natSum_congr
      intro d _
      rw [ringHom_map_ringListSum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro w _
      change F'.fn (rT.mul (evalWord rT (twistedGen rR) w) (ιR.fn (x.1 w))) = _
      rw [F'.map_mul, hF'_word w, hF'r (x.1 w)]

-- ============================================================================
-- Section 2: Part 2 — Cohn's Weak Algorithm & Regular Coherence of T_k(⊕ σ_i(k))
-- ============================================================================

-- Degree / rank of an element of T_k(⊕ σ_i(k))
private def HasDegLe {k : Type} (fk : FieldData k) {n : Nat}
    (x : TwistedElem fk.toRingData n) (d : Nat) : Prop :=
  ∀ w, d < w.length → x.1 w = fk.zero

private theorem exists_exact_deg {k : Type} (fk : FieldData k) {n : Nat}
    (x : TwistedElem fk.toRingData n) (hne : ∃ w, x.1 w ≠ fk.zero) :
    ∃ d : Nat, (∃ w, w.length = d ∧ x.1 w ≠ fk.zero) ∧ HasDegLe fk x d := by
  rcases x.2 with ⟨N, hN⟩
  have haux : ∀ M, HasDegLe fk x M → (∃ w, x.1 w ≠ fk.zero) →
      ∃ d, (∃ w, w.length = d ∧ x.1 w ≠ fk.zero) ∧ HasDegLe fk x d := by
    intro M
    induction M with
    | zero =>
      intro h0 ⟨w, hw⟩
      have hlen : w.length = 0 := Classical.byContradiction fun hpos =>
        hw (h0 w (Nat.pos_of_ne_zero hpos))
      exact ⟨0, ⟨w, hlen, hw⟩, h0⟩
    | succ M ih =>
      intro hM hne'
      by_cases hex : ∃ w, w.length = M + 1 ∧ x.1 w ≠ fk.zero
      · exact ⟨M + 1, hex, hM⟩
      · apply ih
        · intro w hw
          by_cases hgt : M + 1 < w.length
          · exact hM w hgt
          · have heq : w.length = M + 1 := by omega
            exact Classical.byContradiction fun hne0 => hex ⟨w, heq, hne0⟩
        · exact hne'
  exact haux N hN hne

open Classical in
private noncomputable def tRank {k : Type} (fk : FieldData k) {n : Nat}
    (x : TwistedElem fk.toRingData n) : Nat :=
  if h : ∃ w, x.1 w ≠ fk.zero then Classical.choose (exists_exact_deg fk x h) + 1 else 0

private theorem tRank_eq_zero_iff {k : Type} (fk : FieldData k) {n : Nat}
    {σ : Fin n → RingHom fk.toRingData fk.toRingData} (x : TwistedElem fk.toRingData n) :
    tRank fk x = 0 ↔ x = (twistedRing fk.toRingData n σ).zero := by
  simp only [tRank]
  split
  · rename_i h
    constructor
    · intro h0; exact absurd h0 (Nat.succ_ne_zero _)
    · intro hx; exfalso; rcases h with ⟨w, hw⟩; rw [hx] at hw; exact hw rfl
  · rename_i h
    constructor
    · intro _
      apply twistedElem_ext
      intro w
      exact Classical.byContradiction fun hw => h ⟨w, hw⟩
    · intro _; rfl

private theorem tRank_pos_spec {k : Type} (fk : FieldData k) {n : Nat}
    (x : TwistedElem fk.toRingData n) (hpos : 0 < tRank fk x) :
    (∃ w, w.length = tRank fk x - 1 ∧ x.1 w ≠ fk.zero) ∧ HasDegLe fk x (tRank fk x - 1) := by
  simp only [tRank] at hpos ⊢
  split at hpos
  · rename_i h
    simp only [h, ↓reduceDIte, Nat.add_sub_cancel]
    exact Classical.choose_spec (exists_exact_deg fk x h)
  · exact absurd hpos (Nat.lt_irrefl 0)

private theorem tRank_lt_of_deg_lt {k : Type} (fk : FieldData k) {n : Nat}
    (x : TwistedElem fk.toRingData n) {d : Nat}
    (h1 : ∀ w, d ≤ w.length → x.1 w = fk.zero) : tRank fk x ≤ d := by
  by_cases hpos : 0 < tRank fk x
  · rcases (tRank_pos_spec fk x hpos).1 with ⟨w, hwlen, hwnz⟩
    exact Classical.byContradiction fun hgt => hwnz (h1 w (by omega))
  · omega

private theorem fin_exists_max {p : Nat} (P : Fin p → Prop) (f : Fin p → Nat)
    (hne : ∃ i, P i) : ∃ i₀, P i₀ ∧ ∀ i, P i → f i ≤ f i₀ := by
  induction p with
  | zero => rcases hne with ⟨i, _⟩; exact Fin.elim0 i
  | succ p ih =>
    by_cases htail : ∃ j : Fin p, P j.succ
    · rcases ih (fun j => P j.succ) (fun j => f j.succ) htail with ⟨j₀, hj₀P, hj₀max⟩
      by_cases h0 : P ⟨0, Nat.zero_lt_succ p⟩
      · by_cases hcmp : f ⟨0, Nat.zero_lt_succ p⟩ ≤ f j₀.succ
        · refine ⟨j₀.succ, hj₀P, fun i hi => ?_⟩
          cases i using Fin.cases with
          | zero => exact hcmp
          | succ j => exact hj₀max j hi
        · refine ⟨⟨0, Nat.zero_lt_succ p⟩, h0, fun i hi => ?_⟩
          cases i using Fin.cases with
          | zero => exact Nat.le_refl _
          | succ j => exact Nat.le_trans (hj₀max j hi) (Nat.le_of_not_le hcmp)
      · refine ⟨j₀.succ, hj₀P, fun i hi => ?_⟩
        cases i using Fin.cases with
        | zero => exact absurd hi h0
        | succ j => exact hj₀max j hi
    · rcases hne with ⟨i, hi⟩
      cases i using Fin.cases with
      | zero =>
        refine ⟨⟨0, Nat.zero_lt_succ p⟩, hi, fun j hj => ?_⟩
        cases j using Fin.cases with
        | zero => exact Nat.le_refl _
        | succ j' => exact absurd ⟨j', hj⟩ htail
      | succ j => exact absurd ⟨j, hi⟩ htail

-- Cohn's Weak Algorithm reduction step for twisted free algebras T_k(⊕ σ_i(k))
private theorem weak_alg_step {k : Type} (fk : FieldData k) {n p : Nat}
    (σ : Fin n → RingAut fk.toRingData)
    (a b : Fin p → TwistedElem fk.toRingData n)
    (ha_nz : ∀ i, a i ≠ (twistedRing fk.toRingData n (fun j => (σ j).toHom)).zero)
    (hb_nz : ∃ i, b i ≠ (twistedRing fk.toRingData n (fun j => (σ j).toHom)).zero)
    (hrel : finSum (twistedRing fk.toRingData n (fun j => (σ j).toHom))
      (fun i => (twistedRing fk.toRingData n (fun j => (σ j).toHom)).mul (a i) (b i)) =
      (twistedRing fk.toRingData n (fun j => (σ j).toHom)).zero) :
    ∃ (i₀ : Fin p) (q : Fin p → TwistedElem fk.toRingData n),
      q i₀ = (twistedRing fk.toRingData n (fun j => (σ j).toHom)).zero ∧
      tRank fk ((twistedRing fk.toRingData n (fun j => (σ j).toHom)).add (a i₀)
        (finSum (twistedRing fk.toRingData n (fun j => (σ j).toHom))
          (fun i => (twistedRing fk.toRingData n (fun j => (σ j).toHom)).mul (a i) (q i)))) <
        tRank fk (a i₀) := by
  let σH := fun j => (σ j).toHom
  let rT := twistedRing fk.toRingData n σH
  have ha_pos : ∀ i, 0 < tRank fk (a i) := fun i =>
    Nat.pos_of_ne_zero (fun h0 => ha_nz i ((tRank_eq_zero_iff fk (σ := σH) (a i)).mp h0))
  let degA : Fin p → Nat := fun i => tRank fk (a i) - 1
  let degB : Fin p → Nat := fun i => tRank fk (b i) - 1
  let Pnz : Fin p → Prop := fun i => b i ≠ rT.zero
  rcases fin_exists_max Pnz (fun i => degA i + degB i) hb_nz with ⟨i_max, hi_max_nz, hi_max⟩
  let D : Nat := degA i_max + degB i_max
  let Ptop : Fin p → Prop := fun i => Pnz i ∧ degA i + degB i = D
  rcases fin_exists_max Ptop degA ⟨i_max, hi_max_nz, rfl⟩ with ⟨i₀, ⟨hi₀_nz, hi₀_D⟩, hi₀_max⟩
  have hb₀_pos : 0 < tRank fk (b i₀) :=
    Nat.pos_of_ne_zero (fun h0 => hi₀_nz ((tRank_eq_zero_iff fk (σ := σH) (b i₀)).mp h0))
  rcases (tRank_pos_spec fk (b i₀) hb₀_pos).1 with ⟨v, hv_len, hv_nz⟩
  let c : k := (b i₀).1 v
  open Classical in
  let q : Fin p → TwistedElem fk.toRingData n := fun i =>
    if h : i ≠ i₀ ∧ Ptop i then
      ⟨fun w =>
        if w.length = degA i₀ - degA i then
          wordTwistInv σ v (fk.mul ((b i).1 (w ++ v)) (fk.inv c))
        else fk.zero,
       ⟨degA i₀ - degA i, fun w hw => by
         have hne : w.length ≠ degA i₀ - degA i := Nat.ne_of_gt hw
         simp only [hne, ↓reduceIte]⟩⟩
    else rT.zero
  refine ⟨i₀, q, ?_, ?_⟩
  · have hnot : ¬ (i₀ ≠ i₀ ∧ Ptop i₀) := fun h => h.1 rfl
    simp only [q, hnot, ↓reduceDIte]; rfl
  · -- Show tRank (a i₀ + ∑ a i * q i) < tRank (a i₀), i.e., ≤ degA i₀
    let a' := rT.add (a i₀) (finSum rT (fun i => rT.mul (a i) (q i)))
    have hfinSum_coeff : ∀ {q : Nat} (g : Fin q → TwistedElem fk.toRingData n) (w : List (Fin n)),
        (finSum rT g).1 w = finSum fk.toRingData (fun i => (g i).1 w) := by
      intro q g w
      induction q with
      | zero => rfl
      | succ q ih =>
        simp only [finSum]
        exact congrArg (fk.add ((g ⟨0, Nat.zero_lt_succ q⟩).1 w)) (ih (fun j => g j.succ))
    have ha'_vanish : ∀ w, degA i₀ ≤ w.length → a'.1 w = fk.zero := by
      intro u hu_ge
      change fk.add ((a i₀).1 u) ((finSum rT (fun i => rT.mul (a i) (q i))).1 u) = fk.zero
      rw [hfinSum_coeff]
      by_cases hu_gt : degA i₀ < u.length
      · have h0 : (a i₀).1 u = fk.zero := (tRank_pos_spec fk (a i₀) (ha_pos i₀)).2 u hu_gt
        have hsum0 : finSum fk.toRingData (fun i => (rT.mul (a i) (q i)).1 u) = fk.zero := by
          rw [finSum_congr fk.toRingData (g := fun _ => fk.zero), finSum_zero]
          intro i
          change natSum fk.toRingData (u.length + 1) _ = fk.zero
          rw [natSum_congr fk.toRingData _ (g := fun _ => fk.zero), natSum_zero]
          intro j hj
          by_cases htop : i ≠ i₀ ∧ Ptop i
          · have hdegle : degA i ≤ degA i₀ := hi₀_max i htop.2
            by_cases hja : degA i < j
            · have hlen : (u.take j).length = j := List.length_take_of_le (Nat.le_of_lt_succ hj)
              have hgt : tRank fk (a i) - 1 < (u.take j).length := by dsimp only [degA] at hja; omega
              rw [(tRank_pos_spec fk (a i) (ha_pos i)).2 (u.take j) hgt,
                  wordTwist_zero, ring_zero_mul]
            · have hq0 : (q i).1 (u.drop j) = fk.zero := by
                have hlen : (u.drop j).length = u.length - j := List.length_drop
                have hne : (u.drop j).length ≠ degA i₀ - degA i := by omega
                have hq_eq : (q i).1 = fun w =>
                    if w.length = degA i₀ - degA i then wordTwistInv σ v (fk.mul ((b i).1 (w ++ v)) (fk.inv c)) else fk.zero := by
                  have h1 : q i = ⟨fun w =>
                      if w.length = degA i₀ - degA i then wordTwistInv σ v (fk.mul ((b i).1 (w ++ v)) (fk.inv c)) else fk.zero,
                      ⟨degA i₀ - degA i, fun w hw => by
                        have hne' : w.length ≠ degA i₀ - degA i := Nat.ne_of_gt hw
                        simp only [hne', ↓reduceIte]⟩⟩ := dif_pos htop
                  exact congrArg Subtype.val h1
                rw [hq_eq]
                dsimp only
                rw [if_neg hne]
              rw [hq0, ring_mul_zero]
          · have hq0 : (q i).1 (u.drop j) = fk.zero := by simp only [q, htop, ↓reduceDIte]; rfl
            rw [hq0, ring_mul_zero]
        rw [h0, hsum0, fk.zero_add]
      · -- u.length = degA i₀: compare with coefficient of u ++ v in hrel!
        have hu_len : u.length = degA i₀ := by omega
        have hrel_uv : finSum fk.toRingData (fun i => (rT.mul (a i) (b i)).1 (u ++ v)) = fk.zero := by
          have h1 := congrArg (fun (t : TwistedElem fk.toRingData n) => t.1 (u ++ v)) hrel
          rw [hfinSum_coeff] at h1
          exact h1
        have huv_len : (u ++ v).length = D := by
          rw [List.length_append, hu_len, hv_len, hi₀_D]
        -- For each i, compute (a i * b i)(u ++ v)
        have hterm_ab : ∀ i, (rT.mul (a i) (b i)).1 (u ++ v) =
            if i = i₀ then fk.mul (wordTwist σH v ((a i₀).1 u)) c
            else fk.mul (wordTwist σH v ((rT.mul (a i) (q i)).1 u)) c := by
          intro i
          by_cases heq : i = i₀
          · subst i
            simp only [↓reduceIte]
            change natSum fk.toRingData ((u ++ v).length + 1) _ = _
            rw [natSum_single fk.toRingData ((u ++ v).length + 1) (degA i₀) _ (by omega)]
            · rw [← hu_len, List.take_left, List.drop_left]
            · intro j hj hne
              by_cases hjgt : degA i₀ < j
              · have hlen : ((u ++ v).take j).length = j := List.length_take_of_le (Nat.le_of_lt_succ hj)
                have hgt : tRank fk (a i₀) - 1 < ((u ++ v).take j).length := by dsimp only [degA] at hjgt; omega
                rw [(tRank_pos_spec fk (a i₀) (ha_pos i₀)).2 ((u ++ v).take j) hgt,
                    wordTwist_zero, ring_zero_mul]
              · have hlen : ((u ++ v).drop j).length = (u ++ v).length - j := List.length_drop
                have hgt : tRank fk (b i₀) - 1 < ((u ++ v).drop j).length := by dsimp only [degA, degB] at hjgt hne hi₀_D; omega
                rw [(tRank_pos_spec fk (b i₀) hb₀_pos).2 ((u ++ v).drop j) hgt,
                    ring_mul_zero]
          · simp only [heq, ↓reduceIte]
            by_cases htop : Ptop i
            · have hdegle : degA i ≤ degA i₀ := hi₀_max i htop
              have hbi_pos : 0 < tRank fk (b i) :=
                Nat.pos_of_ne_zero (fun h0 => htop.1 ((tRank_eq_zero_iff fk (σ := σH) (b i)).mp h0))
              -- LHS: (a i * b i)(u ++ v) has only j = degA i
              have hLHS : (rT.mul (a i) (b i)).1 (u ++ v) =
                  fk.mul (wordTwist σH ((u ++ v).drop (degA i)) ((a i).1 ((u ++ v).take (degA i))))
                    ((b i).1 ((u ++ v).drop (degA i))) := by
                change natSum fk.toRingData ((u ++ v).length + 1) _ = _
                rw [natSum_single fk.toRingData ((u ++ v).length + 1) (degA i) _ (by omega)]
                intro j hj hne
                by_cases hjgt : degA i < j
                · have hlen : ((u ++ v).take j).length = j := List.length_take_of_le (Nat.le_of_lt_succ hj)
                  have hgt : tRank fk (a i) - 1 < ((u ++ v).take j).length := by dsimp only [degA] at hjgt; omega
                  rw [(tRank_pos_spec fk (a i) (ha_pos i)).2 ((u ++ v).take j) hgt,
                      wordTwist_zero, ring_zero_mul]
                · have hlen : ((u ++ v).drop j).length = (u ++ v).length - j := List.length_drop
                  have hgt : tRank fk (b i) - 1 < ((u ++ v).drop j).length := by
                    have hD : degA i + degB i = D := htop.2
                    dsimp only [degA, degB] at hjgt hne hD
                    omega
                  rw [(tRank_pos_spec fk (b i) hbi_pos).2 ((u ++ v).drop j) hgt,
                      ring_mul_zero]
              -- RHS: (a i * q i)(u) has only j = degA i
              have hRHS : (rT.mul (a i) (q i)).1 u =
                  fk.mul (wordTwist σH (u.drop (degA i)) ((a i).1 (u.take (degA i))))
                    ((q i).1 (u.drop (degA i))) := by
                change natSum fk.toRingData (u.length + 1) _ = _
                rw [natSum_single fk.toRingData (u.length + 1) (degA i) _ (by omega)]
                intro j hj hne
                have hq0 : (q i).1 (u.drop j) = fk.zero := by
                  simp only [q, heq, htop, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
                  have hlen : (u.drop j).length = u.length - j := List.length_drop
                  have hne' : (u.drop j).length ≠ degA i₀ - degA i := by omega
                  simp only [hne', ↓reduceIte]
                rw [hq0, ring_mul_zero]
              rw [hLHS, hRHS]
              have htake_uv : (u ++ v).take (degA i) = u.take (degA i) := by
                rw [List.take_append_of_le_length (by omega)]
              have hdrop_uv : (u ++ v).drop (degA i) = u.drop (degA i) ++ v := by
                rw [List.drop_append_of_le_length (by omega)]
              have hq_val : (q i).1 (u.drop (degA i)) =
                  wordTwistInv σ v (fk.mul ((b i).1 (u.drop (degA i) ++ v)) (fk.inv c)) := by
                simp only [q, heq, htop, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
                have hlen : (u.drop (degA i)).length = degA i₀ - degA i := by
                  rw [List.length_drop, hu_len]
                simp only [hlen, ↓reduceIte]
              rw [htake_uv, hdrop_uv, hq_val, wordTwist_mul, wordTwist_right_inv,
                  ← wordTwist_append, fk.mul_assoc, fk.mul_assoc,
                  fk.mul_comm (fk.inv c) c, fk.mul_inv c hv_nz, fk.mul_one]
            · -- Not Ptop i: both sides are 0!
              have hq0 : q i = rT.zero := by
                have hnot : ¬ (i ≠ i₀ ∧ Ptop i) := fun h => htop h.2
                simp only [q, hnot, ↓reduceDIte]
              have hR0 : (rT.mul (a i) (q i)).1 u = fk.zero := by
                rw [hq0, ring_mul_zero rT]; rfl
              rw [hR0, wordTwist_zero, ring_zero_mul]
              by_cases hbi0 : b i = rT.zero
              · rw [hbi0, ring_mul_zero rT]; rfl
              · have hlt : degA i + degB i < D := Classical.byContradiction fun hge => by
                  have hle := hi_max i hbi0
                  exact htop ⟨hbi0, by omega⟩
                have hbi_pos : 0 < tRank fk (b i) :=
                  Nat.pos_of_ne_zero (fun h0 => hbi0 ((tRank_eq_zero_iff fk (σ := σH) (b i)).mp h0))
                change natSum fk.toRingData ((u ++ v).length + 1) _ = fk.zero
                rw [natSum_congr fk.toRingData _ (g := fun _ => fk.zero), natSum_zero]
                intro j hj
                by_cases hjgt : degA i < j
                · have hlen : ((u ++ v).take j).length = j := List.length_take_of_le (Nat.le_of_lt_succ hj)
                  have hgt : tRank fk (a i) - 1 < ((u ++ v).take j).length := by dsimp only [degA] at hjgt; omega
                  rw [(tRank_pos_spec fk (a i) (ha_pos i)).2 ((u ++ v).take j) hgt,
                      wordTwist_zero, ring_zero_mul]
                · have hlen : ((u ++ v).drop j).length = (u ++ v).length - j := List.length_drop
                  have hgt : tRank fk (b i) - 1 < ((u ++ v).drop j).length := by dsimp only [degA, degB] at hjgt hlt; omega
                  rw [(tRank_pos_spec fk (b i) hbi_pos).2 ((u ++ v).drop j) hgt,
                      ring_mul_zero]
        -- Combine hrel_uv and hterm_ab!
        rw [finSum_congr fk.toRingData hterm_ab] at hrel_uv
        have hsum_eq : finSum fk.toRingData (fun i =>
            if i = i₀ then fk.mul (wordTwist σH v ((a i₀).1 u)) c
            else fk.mul (wordTwist σH v ((rT.mul (a i) (q i)).1 u)) c) =
            fk.mul (wordTwist σH v (fk.add ((a i₀).1 u)
              (finSum fk.toRingData (fun i => (rT.mul (a i) (q i)).1 u)))) c := by
          have hqi₀ : (rT.mul (a i₀) (q i₀)).1 u = fk.zero := by
            have hq0 : q i₀ = rT.zero := by simp only [q, ne_eq, not_true_eq_false, false_and, ↓reduceDIte]
            rw [hq0, ring_mul_zero rT]; rfl
          have hwt_finSum : ∀ {m : Nat} (g : Fin m → k),
              wordTwist σH v (finSum fk.toRingData g) =
                finSum fk.toRingData (fun i => wordTwist σH v (g i)) := by
            intro m g
            induction m with
            | zero => exact wordTwist_zero σH v
            | succ m ih => simp only [finSum, wordTwist_add, ih]
          rw [wordTwist_add, hwt_finSum, fk.right_distrib, ← finSum_mul_right]
          have hsplit : finSum fk.toRingData (fun i =>
              if i = i₀ then fk.mul (wordTwist σH v ((a i₀).1 u)) c
              else fk.mul (wordTwist σH v ((rT.mul (a i) (q i)).1 u)) c) =
              fk.add (finSum fk.toRingData (fun i =>
                if i = i₀ then fk.mul (wordTwist σH v ((a i₀).1 u)) c else fk.zero))
                (finSum fk.toRingData (fun i =>
                  if i = i₀ then fk.zero else fk.mul (wordTwist σH v ((rT.mul (a i) (q i)).1 u)) c)) := by
            rw [← finSum_add]
            apply finSum_congr
            intro i
            by_cases h : i = i₀
            · simp only [h, ↓reduceIte, ring_add_zero]
            · simp only [h, ↓reduceIte, fk.zero_add]
          rw [hsplit]
          congr 1
          · rw [finSum_single fk.toRingData i₀]
            · simp only [↓reduceIte]
            · intro i hi; simp only [hi, ↓reduceIte]
          · apply finSum_congr
            intro i
            by_cases h : i = i₀
            · subst h; simp only [↓reduceIte, hqi₀, wordTwist_zero, ring_zero_mul]
            · simp only [h, ↓reduceIte]
        rw [hsum_eq] at hrel_uv
        rcases field_mul_eq_zero fk hrel_uv with hwt0 | hc0
        · have hinv := congrArg (wordTwistInv σ v) hwt0
          rw [wordTwist_left_inv] at hinv
          have hz0 : wordTwistInv σ v fk.zero = fk.zero := by
            have := wordTwist_left_inv σ v fk.zero
            rw [wordTwist_zero] at this
            exact this
          rw [hz0] at hinv
          exact hinv
        · exact absurd hc0 hv_nz
    have hle := tRank_lt_of_deg_lt fk a' ha'_vanish
    have hpos := ha_pos i₀
    dsimp only [degA] at hle
    change tRank fk a' < tRank fk (a i₀)
    omega

-- Linear map T^p → T defined by a tuple a : Fin p → T
private def linCombHom {R : Type} (rR : RingData R) {p : Nat} (a : Fin p → R) :
    RightModHom (finFreeMod rR p) (finFreeMod rR 1) where
  fn := fun x _ => finSum rR (fun i => rR.mul (a i) (x i))
  map_zero := funext (fun _ => by
    change finSum rR (fun i => rR.mul (a i) rR.zero) = rR.zero
    rw [finSum_congr rR (fun i => ring_mul_zero rR (a i)), finSum_zero])
  map_add := fun x y => funext (fun _ => by
    change finSum rR (fun i => rR.mul (a i) (rR.add (x i) (y i))) =
      rR.add (finSum rR (fun i => rR.mul (a i) (x i))) (finSum rR (fun i => rR.mul (a i) (y i)))
    rw [finSum_congr rR (fun i => rR.left_distrib (a i) (x i) (y i)), finSum_add])
  map_smul := fun x r => funext (fun _ => by
    change finSum rR (fun i => rR.mul (a i) (rR.mul (x i) r)) = rR.mul (finSum rR (fun i => rR.mul (a i) (x i))) r
    rw [← finSum_mul_right]
    exact finSum_congr rR (fun i => (rR.mul_assoc (a i) (x i) r).symm))

private def natFinSum : {p : Nat} → (Fin p → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + natFinSum (fun i => f i.succ)

private theorem natFinSum_lt_of_update {p : Nat} (f g : Fin p → Nat) (i₀ : Fin p)
    (hlt : g i₀ < f i₀) (heq : ∀ i, i ≠ i₀ → g i = f i) :
    natFinSum g < natFinSum f := by
  induction p with
  | zero => exact Fin.elim0 i₀
  | succ p ih =>
    cases i₀ using Fin.cases with
    | zero =>
      have htail : natFinSum (fun j => g j.succ) = natFinSum (fun j => f j.succ) := by
        have h : (fun j : Fin p => g j.succ) = fun j => f j.succ :=
          funext (fun j => heq j.succ (Fin.succ_ne_zero j))
        rw [h]
      have h0eq : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) = 0 := Fin.ext rfl
      simp only [natFinSum, h0eq]; omega
    | succ j₀ =>
      have h0 : g ⟨0, Nat.zero_lt_succ p⟩ = f ⟨0, Nat.zero_lt_succ p⟩ :=
        heq ⟨0, Nat.zero_lt_succ p⟩ (Fin.succ_ne_zero j₀).symm
      have htail := ih (fun j => f j.succ) (fun j => g j.succ) j₀ hlt
        (fun j hj => heq j.succ (fun h => hj (Fin.succ_inj.mp h)))
      simp only [natFinSum]; omega

-- Base case m = 1: for any a : Fin p → T, both im(φ_a) and ker(φ_a) are free of finite rank
private theorem weak_alg_m1 {k : Type} (fk : FieldData k) {n : Nat}
    (σ : Fin n → RingAut fk.toRingData) :
    ∀ (p : Nat) (a : Fin p → TwistedElem fk.toRingData n),
      let rT := twistedRing fk.toRingData n (fun j => (σ j).toHom)
      (∃ (r : Nat) (ψ : RightModHom (finFreeMod rT r) (finFreeMod rT 1)),
        (∀ u v, ψ.fn u = ψ.fn v → u = v) ∧
        (∀ y, (∃ x, (linCombHom rT a).fn x = y) ↔ (∃ z, ψ.fn z = y))) ∧
      (∃ (s : Nat) (κ : RightModHom (finFreeMod rT s) (finFreeMod rT p)),
        (∀ u v, κ.fn u = κ.fn v → u = v) ∧
        (∀ x, (linCombHom rT a).fn x = (finFreeMod rT 1).zero ↔ (∃ z, κ.fn z = x))) := by
  let σH := fun j => (σ j).toHom
  let rT := twistedRing fk.toRingData n σH
  intro p
  induction p with
  | zero =>
    intro a
    refine ⟨⟨0, linCombHom rT a, fun u v _ => funext (fun i => Fin.elim0 i),
        fun _ => Iff.rfl⟩,
      ⟨0, { fn := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
        fun _ _ h => h,
        fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => funext (fun _ => rfl)⟩⟩⟩
  | succ p ih_p =>
    -- Strong induction on S = natFinSum (fun i => tRank fk (a i))
    have hstrong : ∀ (S : Nat) (a : Fin (p + 1) → TwistedElem fk.toRingData n),
        natFinSum (fun i => tRank fk (a i)) ≤ S →
        (∃ (r : Nat) (ψ : RightModHom (finFreeMod rT r) (finFreeMod rT 1)),
          (∀ u v, ψ.fn u = ψ.fn v → u = v) ∧
          (∀ y, (∃ x, (linCombHom rT a).fn x = y) ↔ (∃ z, ψ.fn z = y))) ∧
        (∃ (s : Nat) (κ : RightModHom (finFreeMod rT s) (finFreeMod rT (p + 1))),
          (∀ u v, κ.fn u = κ.fn v → u = v) ∧
          (∀ x, (linCombHom rT a).fn x = (finFreeMod rT 1).zero ↔ (∃ z, κ.fn z = x))) := by
      intro S
      induction S with
      | zero =>
        intro a hS
        have ha0 : ∀ i, a i = rT.zero := by
          intro i
          have hle : tRank fk (a i) ≤ natFinSum (fun j => tRank fk (a j)) := by
            clear hS
            have : ∀ {m : Nat} (f : Fin m → Nat) (j : Fin m), f j ≤ natFinSum f := by
              intro m f j
              induction m with
              | zero => exact Fin.elim0 j
              | succ m ihm =>
                cases j using Fin.cases with
                | zero =>
                  have h0eq : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
                  simp only [natFinSum, h0eq]; omega
                | succ j' => have := ihm (fun l => f l.succ) j'; simp only [natFinSum]; omega
            exact this (fun j => tRank fk (a j)) i
          exact (tRank_eq_zero_iff fk (σ := σH) (a i)).mp (by omega)
        have hzero_map : ∀ x, (linCombHom rT a).fn x = (finFreeMod rT 1).zero := by
          intro x; funext _
          change finSum rT (fun i => rT.mul (a i) (x i)) = rT.zero
          rw [finSum_congr rT (fun i => by rw [ha0 i, ring_zero_mul]), finSum_zero]
        refine ⟨⟨0, linCombHom rT (fun i : Fin 0 => Fin.elim0 i),
            fun u v _ => funext (fun i => Fin.elim0 i),
            fun y => ⟨fun ⟨x, hx⟩ => ⟨fun i => Fin.elim0 i, by rw [← hx, hzero_map x]; rfl⟩,
              fun ⟨_, hz⟩ => ⟨(finFreeMod rT (p + 1)).zero, by rw [hzero_map, ← hz]; rfl⟩⟩⟩,
          ⟨p + 1, { fn := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
            fun _ _ h => h,
            fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => hzero_map x⟩⟩⟩
      | succ S ih_S =>
        intro a hS
        -- Case 1: linCombHom rT a is already injective
        by_cases hinj : ∀ x, (linCombHom rT a).fn x = (finFreeMod rT 1).zero → x = (finFreeMod rT (p + 1)).zero
        · refine ⟨⟨p + 1, linCombHom rT a, modHom_inj_of_ker_zero _ hinj, fun _ => Iff.rfl⟩,
            ⟨0, { fn := fun _ => (finFreeMod rT (p + 1)).zero, map_zero := rfl,
                  map_add := fun _ _ => ((finFreeMod rT (p + 1)).zero_add _).symm,
                  map_smul := fun _ r => (mod_zero_smul (finFreeMod rT (p + 1)) r).symm },
              fun u v _ => funext (fun i => Fin.elim0 i),
              fun x => ⟨fun hx => ⟨fun i => Fin.elim0 i, (hinj x hx).symm⟩,
                fun ⟨_, hz⟩ => by rw [← hz]; exact (linCombHom rT a).map_zero⟩⟩⟩
        · -- Not injective: check if some a i₀ = 0
          by_cases hhas0 : ∃ i₀, a i₀ = rT.zero
          · rcases hhas0 with ⟨i₀, hi₀⟩
            -- Swap i₀ with 0 via a bijection!
            let sw : Fin (p + 1) → Fin (p + 1) := fun j =>
              if j = i₀ then ⟨0, Nat.zero_lt_succ p⟩
              else if j = ⟨0, Nat.zero_lt_succ p⟩ then i₀ else j
            have hsw_inv : ∀ j, sw (sw j) = j := by
              intro j
              by_cases h1 : j = i₀
              · subst h1
                by_cases h2 : j = ⟨0, Nat.zero_lt_succ p⟩
                · subst h2; simp only [sw, ↓reduceIte]
                · simp only [sw, ↓reduceIte, Ne.symm h2]
              · by_cases h2 : j = ⟨0, Nat.zero_lt_succ p⟩
                · subst h2; simp only [sw, h1, ↓reduceIte]
                · simp only [sw, h1, h2, ↓reduceIte]
            have hsw0 : sw ⟨0, Nat.zero_lt_succ p⟩ = i₀ := by
              by_cases h : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) = i₀
              · simp only [sw, h, ↓reduceIte]
              · simp only [sw, h, ↓reduceIte]
            let a_sw : Fin (p + 1) → TwistedElem fk.toRingData n := fun j => a (sw j)
            have ha_sw0 : a_sw ⟨0, Nat.zero_lt_succ p⟩ = rT.zero := by simp only [a_sw, hsw0, hi₀]
            let a_tail : Fin p → TwistedElem fk.toRingData n := fun j => a_sw j.succ
            have hlin_sw : ∀ x : Fin (p + 1) → TwistedElem fk.toRingData n,
                (linCombHom rT a).fn x = (linCombHom rT a_tail).fn (fun j => x (sw j.succ)) := by
              intro x; funext _
              change finSum rT (fun j => rT.mul (a j) (x j)) =
                finSum rT (fun j : Fin p => rT.mul (a (sw j.succ)) (x (sw j.succ)))
              have hperm : finSum rT (fun j => rT.mul (a j) (x j)) =
                  finSum rT (fun j => rT.mul (a (sw j)) (x (sw j))) := by
                have hbij : ∀ (g : Fin (p + 1) → TwistedElem fk.toRingData n),
                    finSum rT g = finSum rT (fun j => g (sw j)) := by
                  intro g
                  by_cases hi0 : i₀ = ⟨0, Nat.zero_lt_succ p⟩
                  · subst hi0
                    apply finSum_congr; intro j
                    by_cases h : j = ⟨0, Nat.zero_lt_succ p⟩ <;> simp only [sw, h, ↓reduceIte]
                  · -- Split off 0 and i₀ using finSum_add
                    let g_fix : Fin (p + 1) → TwistedElem fk.toRingData n := fun j =>
                      if j = ⟨0, Nat.zero_lt_succ p⟩ ∨ j = i₀ then rT.zero else g j
                    let g_0 : Fin (p + 1) → TwistedElem fk.toRingData n := fun j =>
                      if j = ⟨0, Nat.zero_lt_succ p⟩ then g j else rT.zero
                    let g_i0 : Fin (p + 1) → TwistedElem fk.toRingData n := fun j =>
                      if j = i₀ then g j else rT.zero
                    have hdecomp : ∀ j, g j = rT.add (g_fix j) (rT.add (g_0 j) (g_i0 j)) := by
                      intro j
                      by_cases h1 : j = ⟨0, Nat.zero_lt_succ p⟩
                      · subst h1; simp only [g_fix, g_0, g_i0, true_or, ↓reduceIte, Ne.symm hi0,
                            rT.zero_add, ring_add_zero]
                      · by_cases h2 : j = i₀
                        · subst h2; simp only [g_fix, g_0, g_i0, or_true, ↓reduceIte, h1, rT.zero_add]
                        · simp only [g_fix, g_0, g_i0, h1, h2, or_self, ↓reduceIte, ring_add_zero]
                    have hdecomp_sw : ∀ j, g (sw j) = rT.add (g_fix j) (rT.add (g_0 (sw j)) (g_i0 (sw j))) := by
                      intro j
                      by_cases h1 : j = ⟨0, Nat.zero_lt_succ p⟩
                      · subst h1; simp only [g_fix, g_0, g_i0, hsw0, true_or, ↓reduceIte, hi0, rT.zero_add]
                      · by_cases h2 : j = i₀
                        · subst h2
                          have hswi : sw j = ⟨0, Nat.zero_lt_succ p⟩ := by simp only [sw, ↓reduceIte]
                          simp only [g_fix, g_0, g_i0, hswi, or_true, ↓reduceIte, Ne.symm hi0,
                              rT.zero_add, ring_add_zero]
                        · have hswj : sw j = j := by simp only [sw, h1, h2, ↓reduceIte]
                          simp only [g_fix, g_0, g_i0, hswj, h1, h2, or_self, ↓reduceIte, ring_add_zero]
                    rw [finSum_congr rT hdecomp, finSum_congr rT hdecomp_sw,
                        finSum_add, finSum_add, finSum_add, finSum_add]
                    congr 1
                    rw [finSum_single rT ⟨0, Nat.zero_lt_succ p⟩ g_0 (fun j hj => by simp only [g_0, hj, ↓reduceIte]),
                        finSum_single rT i₀ g_i0 (fun j hj => by simp only [g_i0, hj, ↓reduceIte]),
                        finSum_single rT i₀ (fun j => g_0 (sw j)) (fun j hj => by
                          simp only [g_0]
                          have hne : sw j ≠ ⟨0, Nat.zero_lt_succ p⟩ := fun h => hj (by rw [← hsw_inv j, h, hsw0])
                          simp only [hne, ↓reduceIte]),
                        finSum_single rT ⟨0, Nat.zero_lt_succ p⟩ (fun j => g_i0 (sw j)) (fun j hj => by
                          simp only [g_i0]
                          have hne : sw j ≠ i₀ := fun h => hj (by rw [← hsw_inv j, h]; simp only [sw, ↓reduceIte])
                          simp only [hne, ↓reduceIte])]
                    have hswi : sw i₀ = ⟨0, Nat.zero_lt_succ p⟩ := by simp only [sw, ↓reduceIte]
                    simp only [g_0, g_i0, hswi, hsw0, ↓reduceIte, rT.add_comm]
                exact hbij (fun j => rT.mul (a j) (x j))
              rw [hperm]
              simp only [finSum, hsw0, hi₀, ring_zero_mul, rT.zero_add]
            rcases ih_p a_tail with ⟨⟨r, ψ, hψ_inj, hψ_im⟩, ⟨s, κ_t, hκ_inj, hκ_ker⟩⟩
            refine ⟨⟨r, ψ, hψ_inj, fun y => ?_⟩, ?_⟩
            · rw [← hψ_im y]
              constructor
              · rintro ⟨x, hx⟩
                exact ⟨fun j => x (sw j.succ), by rw [← hlin_sw x]; exact hx⟩
              · rintro ⟨x', hx'⟩
                let x : Fin (p + 1) → TwistedElem fk.toRingData n := fun j =>
                  Fin.cases rT.zero x' (sw j)
                refine ⟨x, ?_⟩
                rw [hlin_sw x]
                have hxeq : (fun j : Fin p => x (sw j.succ)) = x' :=
                  funext (fun j => by simp only [x, hsw_inv, Fin.cases_succ])
                rw [hxeq]; exact hx'
            · -- Kernel: Fin (s + 1) → Fin (p + 1), index 0 is free at i₀, succ j goes via κ_t
              let κ : RightModHom (finFreeMod rT (s + 1)) (finFreeMod rT (p + 1)) := {
                fn := fun z j => Fin.cases (z ⟨0, Nat.zero_lt_succ s⟩) (κ_t.fn (fun l => z l.succ)) (sw j)
                map_zero := funext (fun j => by
                  generalize sw j = idx
                  cases idx using Fin.cases with
                  | zero => simp only [Fin.cases_zero]; rfl
                  | succ l => simp only [Fin.cases_succ]; exact congrFun κ_t.map_zero l)
                map_add := fun z₁ z₂ => funext (fun j => by
                  change Fin.cases (rT.add (z₁ ⟨0, Nat.zero_lt_succ s⟩) (z₂ ⟨0, Nat.zero_lt_succ s⟩))
                      (κ_t.fn ((finFreeMod rT s).add (fun l => z₁ l.succ) (fun l => z₂ l.succ))) (sw j) =
                    rT.add (Fin.cases (z₁ ⟨0, Nat.zero_lt_succ s⟩) (κ_t.fn (fun l => z₁ l.succ)) (sw j))
                      (Fin.cases (z₂ ⟨0, Nat.zero_lt_succ s⟩) (κ_t.fn (fun l => z₂ l.succ)) (sw j))
                  generalize sw j = idx
                  cases idx using Fin.cases with
                  | zero => simp only [Fin.cases_zero]
                  | succ l => simp only [Fin.cases_succ]; exact congrFun (κ_t.map_add _ _) l)
                map_smul := fun z r => funext (fun j => by
                  change Fin.cases (rT.mul (z ⟨0, Nat.zero_lt_succ s⟩) r)
                      (κ_t.fn ((finFreeMod rT s).smul (fun l => z l.succ) r)) (sw j) =
                    rT.mul (Fin.cases (z ⟨0, Nat.zero_lt_succ s⟩) (κ_t.fn (fun l => z l.succ)) (sw j)) r
                  generalize sw j = idx
                  cases idx using Fin.cases with
                  | zero => simp only [Fin.cases_zero]
                  | succ l => simp only [Fin.cases_succ]; exact congrFun (κ_t.map_smul _ r) l)
              }
              refine ⟨s + 1, κ, ?_, ?_⟩
              · intro z₁ z₂ hz
                funext l
                cases l using Fin.cases with
                | zero =>
                  have h0 := congrFun hz i₀
                  have hswi : sw i₀ = (0 : Fin (p + 1)) := by
                    have h1 : sw i₀ = ⟨0, Nat.zero_lt_succ p⟩ := by simp only [sw, ↓reduceIte]
                    exact h1.trans (Fin.ext rfl)
                  have h0eq : (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)) = 0 := Fin.ext rfl
                  simpa only [κ, hswi, Fin.cases_zero, h0eq] using h0
                | succ l' =>
                  have htail : κ_t.fn (fun t => z₁ t.succ) = κ_t.fn (fun t => z₂ t.succ) := by
                    funext j
                    have hj := congrFun hz (sw j.succ)
                    simpa only [κ, hsw_inv, Fin.cases_succ] using hj
                  exact congrFun (hκ_inj _ _ htail) l'
              · intro x
                rw [hlin_sw x, hκ_ker]
                constructor
                · rintro ⟨z', hz'⟩
                  let z : Fin (s + 1) → TwistedElem fk.toRingData n := Fin.cases (x i₀) z'
                  refine ⟨z, funext (fun j => ?_)⟩
                  have hj := hsw_inv j
                  cases h : sw j using Fin.cases with
                  | zero =>
                    have h0p : (0 : Fin (p + 1)) = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext rfl
                    have hj_eq : j = i₀ := by rw [← hj, h, h0p, hsw0]
                    have h0s : (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)) = 0 := Fin.ext rfl
                    subst hj_eq; dsimp only [κ, z]; rw [h]; simp only [Fin.cases_zero, h0s]
                  | succ l =>
                    have hj_eq : j = sw l.succ := by rw [← hj, h]
                    have hz_eq : (fun t : Fin s => z t.succ) = z' := funext (fun t => rfl)
                    dsimp only [κ]; rw [h]; simp only [Fin.cases_succ, hz_eq, hz', hj_eq]
                · rintro ⟨z, hz⟩
                  refine ⟨fun l => z l.succ, funext (fun j => ?_)⟩
                  have hj := congrFun hz (sw j.succ)
                  simpa only [κ, hsw_inv, Fin.cases_succ] using hj
          · -- Case 3: all a i ≠ 0, and ∃ b ≠ 0 with φ_a(b) = 0 -> apply weak_alg_step!
            have ha_nz : ∀ i, a i ≠ rT.zero := fun i hi => hhas0 ⟨i, hi⟩
            have hb_ex : ∃ b, (linCombHom rT a).fn b = (finFreeMod rT 1).zero ∧
                ∃ i, b i ≠ rT.zero := Classical.byContradiction fun hno =>
              hinj fun b hb => funext fun i => Classical.byContradiction fun hbi => hno ⟨b, hb, i, hbi⟩
            rcases hb_ex with ⟨b, hb_ker, hb_nz⟩
            have hrel : finSum rT (fun i => rT.mul (a i) (b i)) = rT.zero :=
              congrFun hb_ker ⟨0, Nat.zero_lt_succ 0⟩
            rcases weak_alg_step fk σ a b ha_nz hb_nz hrel with ⟨i₀, q, hqi₀, hrank_lt⟩
            let a' : Fin (p + 1) → TwistedElem fk.toRingData n := fun i =>
              if i = i₀ then rT.add (a i₀) (finSum rT (fun j => rT.mul (a j) (q j))) else a i
            have hsum_lt : natFinSum (fun i => tRank fk (a' i)) < natFinSum (fun i => tRank fk (a i)) :=
              natFinSum_lt_of_update (fun i => tRank fk (a i)) (fun i => tRank fk (a' i)) i₀
                (by simp only [a', ↓reduceIte]; exact hrank_lt)
                (fun i hi => by simp only [a', hi, ↓reduceIte])
            rcases ih_S a' (by omega) with ⟨⟨r, ψ, hψ_inj, hψ_im⟩, ⟨s, κ', hκ'_inj, hκ'_ker⟩⟩
            -- Invertible elementary automorphism E : T^{p+1} → T^{p+1} with φ_a ∘ E = φ_{a'}
            let E : RightModHom (finFreeMod rT (p + 1)) (finFreeMod rT (p + 1)) := {
              fn := fun x j => if j = i₀ then x i₀ else rT.add (x j) (rT.mul (q j) (x i₀))
              map_zero := funext (fun j => by
                by_cases h : j = i₀
                · simp only [h, ↓reduceIte]
                · simp only [h, ↓reduceIte, finFreeMod, ring_mul_zero, rT.zero_add])
              map_add := fun x y => funext (fun j => by
                by_cases h : j = i₀
                · simp only [h, ↓reduceIte, finFreeMod]
                · simp only [h, ↓reduceIte, finFreeMod, rT.left_distrib]
                  rw [rT.add_assoc, ← rT.add_assoc (y j), rT.add_comm (y j),
                      rT.add_assoc (rT.mul (q j) (x i₀)), ← rT.add_assoc])
              map_smul := fun x r => funext (fun j => by
                by_cases h : j = i₀
                · simp only [h, ↓reduceIte, finFreeMod]
                · simp only [h, ↓reduceIte, finFreeMod, rT.right_distrib, rT.mul_assoc])
            }
            let Einv : RightModHom (finFreeMod rT (p + 1)) (finFreeMod rT (p + 1)) := {
              fn := fun x j => if j = i₀ then x i₀ else rT.add (x j) (rT.neg (rT.mul (q j) (x i₀)))
              map_zero := funext (fun j => by
                by_cases h : j = i₀
                · simp only [h, ↓reduceIte]
                · simp only [h, ↓reduceIte, finFreeMod, ring_mul_zero, ring_neg_zero, rT.zero_add])
              map_add := fun x y => funext (fun j => by
                by_cases h : j = i₀
                · simp only [h, ↓reduceIte, finFreeMod]
                · simp only [h, ↓reduceIte, finFreeMod, rT.left_distrib]
                  have hneg : rT.neg (rT.add (rT.mul (q j) (x i₀)) (rT.mul (q j) (y i₀))) =
                      rT.add (rT.neg (rT.mul (q j) (x i₀))) (rT.neg (rT.mul (q j) (y i₀))) := by
                    symm; apply ring_neg_unique rT
                    rw [rT.add_assoc, ← rT.add_assoc (rT.neg (rT.mul (q j) (y i₀))),
                        rT.add_comm (rT.neg (rT.mul (q j) (y i₀))), rT.add_assoc (rT.mul (q j) (x i₀)),
                        rT.add_left_neg, ring_add_zero, rT.add_left_neg]
                  rw [hneg, rT.add_assoc, ← rT.add_assoc (y j), rT.add_comm (y j),
                      rT.add_assoc (rT.neg (rT.mul (q j) (x i₀))), ← rT.add_assoc])
              map_smul := fun x r => funext (fun j => by
                by_cases h : j = i₀
                · simp only [h, ↓reduceIte, finFreeMod]
                · simp only [h, ↓reduceIte, finFreeMod, rT.right_distrib, ring_neg_mul, rT.mul_assoc])
            }
            have hE_Einv : ∀ x, E.fn (Einv.fn x) = x := fun x => funext (fun j => by
              by_cases h : j = i₀
              · subst h; simp only [E, Einv, ↓reduceIte]
              · simp only [E, Einv, h, ↓reduceIte, rT.add_assoc, rT.add_left_neg, ring_add_zero])
            have hEinv_E : ∀ x, Einv.fn (E.fn x) = x := fun x => funext (fun j => by
              by_cases h : j = i₀
              · subst h; simp only [E, Einv, ↓reduceIte]
              · simp only [E, Einv, h, ↓reduceIte, rT.add_assoc, ring_add_right_neg, ring_add_zero])
            have hcomp : ∀ x, (linCombHom rT a).fn (E.fn x) = (linCombHom rT a').fn x := by
              intro x; funext _
              change finSum rT (fun j => rT.mul (a j) (E.fn x j)) =
                finSum rT (fun j => rT.mul (a' j) (x j))
              have h1 : finSum rT (fun j => rT.mul (a j) (E.fn x j)) =
                  rT.add (finSum rT (fun j => rT.mul (a j) (x j)))
                    (finSum rT (fun j => rT.mul (rT.mul (a j) (q j)) (x i₀))) := by
                rw [← finSum_add]
                apply finSum_congr
                intro j
                by_cases h : j = i₀
                · subst j; dsimp only [E]; rw [if_pos rfl, hqi₀, ring_mul_zero, ring_zero_mul, ring_add_zero]
                · simp only [E, h, ↓reduceIte, rT.left_distrib, rT.mul_assoc]
              have h2 : finSum rT (fun j => rT.mul (a' j) (x j)) =
                  rT.add (finSum rT (fun j => rT.mul (a j) (x j)))
                    (rT.mul (finSum rT (fun j => rT.mul (a j) (q j))) (x i₀)) := by
                have hsingle : rT.mul (finSum rT (fun j => rT.mul (a j) (q j))) (x i₀) =
                    finSum rT (fun j => if j = i₀ then rT.mul (finSum rT (fun l => rT.mul (a l) (q l))) (x i₀) else rT.zero) := by
                  symm
                  rw [finSum_single rT i₀]
                  · simp only [↓reduceIte]
                  · intro j hj; simp only [hj, ↓reduceIte]
                rw [hsingle, ← finSum_add]
                apply finSum_congr
                intro j
                by_cases h : j = i₀
                · subst h; simp only [a', ↓reduceIte, rT.right_distrib]
                · simp only [a', h, ↓reduceIte, ring_add_zero]
              rw [h1, h2, finSum_mul_right]
            refine ⟨⟨r, ψ, hψ_inj, fun y => ?_⟩, ?_⟩
            · rw [← hψ_im y]
              constructor
              · rintro ⟨x, hx⟩
                exact ⟨Einv.fn x, by rw [← hcomp, hE_Einv, hx]⟩
              · rintro ⟨x, hx⟩
                exact ⟨E.fn x, by rw [hcomp, hx]⟩
            · let κ : RightModHom (finFreeMod rT s) (finFreeMod rT (p + 1)) := {
                fn := fun z => E.fn (κ'.fn z)
                map_zero := by rw [κ'.map_zero, E.map_zero]
                map_add := fun u v => by rw [κ'.map_add, E.map_add]
                map_smul := fun u r => by rw [κ'.map_smul, E.map_smul]
              }
              refine ⟨s, κ, fun u v huv => hκ'_inj u v (by
                have h := congrArg Einv.fn huv
                simpa only [κ, hEinv_E] using h), fun x => ?_⟩
              constructor
              · intro hx
                have hx' : (linCombHom rT a').fn (Einv.fn x) = (finFreeMod rT 1).zero := by
                  rw [← hcomp, hE_Einv, hx]
                rcases (hκ'_ker (Einv.fn x)).mp hx' with ⟨z, hz⟩
                exact ⟨z, by change E.fn (κ'.fn z) = x; rw [hz, hE_Einv]⟩
              · rintro ⟨z, rfl⟩
                change (linCombHom rT a).fn (E.fn (κ'.fn z)) = _
                rw [hcomp]
                exact (hκ'_ker (κ'.fn z)).mpr ⟨z, rfl⟩
    intro a
    exact hstrong (natFinSum (fun i => tRank fk (a i))) a (Nat.le_refl _)

-- General m: induction on m using weak_alg_m1!
private theorem weak_alg_general {k : Type} (fk : FieldData k) {n : Nat}
    (σ : Fin n → RingAut fk.toRingData) :
    ∀ (m p : Nat)
      (φ : RightModHom (finFreeMod (twistedRing fk.toRingData n (fun j => (σ j).toHom)) p)
        (finFreeMod (twistedRing fk.toRingData n (fun j => (σ j).toHom)) m)),
      let rT := twistedRing fk.toRingData n (fun j => (σ j).toHom)
      (∃ (r : Nat) (ψ : RightModHom (finFreeMod rT r) (finFreeMod rT m)),
        (∀ u v, ψ.fn u = ψ.fn v → u = v) ∧
        (∀ y, (∃ x, φ.fn x = y) ↔ (∃ z, ψ.fn z = y))) ∧
      (∃ (s : Nat) (κ : RightModHom (finFreeMod rT s) (finFreeMod rT p)),
        (∀ u v, κ.fn u = κ.fn v → u = v) ∧
        (∀ x, φ.fn x = (finFreeMod rT m).zero ↔ (∃ z, κ.fn z = x))) := by
  let rT := twistedRing fk.toRingData n (fun j => (σ j).toHom)
  intro m
  induction m with
  | zero =>
    intro p φ
    refine ⟨⟨0, { fn := fun _ => (finFreeMod rT 0).zero, map_zero := rfl,
                  map_add := fun _ _ => funext (fun i => Fin.elim0 i),
                  map_smul := fun _ _ => funext (fun i => Fin.elim0 i) },
        fun u v _ => funext (fun i => Fin.elim0 i),
        fun y => ⟨fun _ => ⟨fun i => Fin.elim0 i, funext (fun i => Fin.elim0 i)⟩,
          fun _ => ⟨(finFreeMod rT p).zero, funext (fun i => Fin.elim0 i)⟩⟩⟩,
      ⟨p, { fn := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
        fun _ _ h => h,
        fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => funext (fun i => Fin.elim0 i)⟩⟩⟩
  | succ m ih =>
    intro p φ
    -- Split φ into head φ₀ : T^p → T^1 and tail φ_t : T^p → T^m
    let a : Fin p → TwistedElem fk.toRingData n := fun i => φ.fn (stdBasis rT i) ⟨0, Nat.zero_lt_succ m⟩
    have hφ0_eq : ∀ x, φ.fn x ⟨0, Nat.zero_lt_succ m⟩ = (linCombHom rT a).fn x ⟨0, Nat.zero_lt_succ 0⟩ := by
      intro x
      have hx := congrArg (fun z => φ.fn z ⟨0, Nat.zero_lt_succ m⟩) (finFreeMod_decomp rT x)
      rw [modHom_map_finSum] at hx
      have heval : ∀ {q : Nat} (g : Fin q → Fin (m + 1) → TwistedElem fk.toRingData n),
          (modFinSum (finFreeMod rT (m + 1)) g) ⟨0, Nat.zero_lt_succ m⟩ =
            finSum rT (fun i => g i ⟨0, Nat.zero_lt_succ m⟩) := by
        intro q g
        induction q with
        | zero => rfl
        | succ q ihq => simp only [modFinSum, finSum]; exact congrArg (rT.add _) (ihq _)
      rw [heval] at hx
      rw [hx]
      apply finSum_congr
      intro i
      rw [φ.map_smul]; rfl
    rcases weak_alg_m1 fk σ p a with ⟨⟨r₀, ψ₀, hψ₀_inj, hψ₀_im⟩, ⟨s₀, κ₀, hκ₀_inj, hκ₀_ker⟩⟩
    -- Lift ψ₀ along linCombHom rT a: get σ₀ : T^{r₀} → T^p with (linCombHom rT a) ∘ σ₀ = ψ₀
    let σ₀_gen : Fin r₀ → Fin p → TwistedElem fk.toRingData n := fun j =>
      Classical.choose ((hψ₀_im (ψ₀.fn (stdBasis rT j))).mpr ⟨stdBasis rT j, rfl⟩)
    have hσ₀_gen : ∀ j, (linCombHom rT a).fn (σ₀_gen j) = ψ₀.fn (stdBasis rT j) := fun j =>
      Classical.choose_spec ((hψ₀_im (ψ₀.fn (stdBasis rT j))).mpr ⟨stdBasis rT j, rfl⟩)
    let σ₀ : RightModHom (finFreeMod rT r₀) (finFreeMod rT p) := {
      fn := fun u => modFinSum (finFreeMod rT p) (fun j => (finFreeMod rT p).smul (σ₀_gen j) (u j))
      map_zero := by
        change modFinSum (finFreeMod rT p) (fun j => (finFreeMod rT p).smul (σ₀_gen j) rT.zero) = (finFreeMod rT p).zero
        rw [modFinSum_congr (finFreeMod rT p) (fun j => mod_smul_zero (finFreeMod rT p) (σ₀_gen j)),
            modFinSum_zero]
      map_add := fun u₁ u₂ => by
        change modFinSum (finFreeMod rT p) (fun j => (finFreeMod rT p).smul (σ₀_gen j) (rT.add (u₁ j) (u₂ j))) = _
        rw [modFinSum_congr (finFreeMod rT p) (fun j => (finFreeMod rT p).add_smul (σ₀_gen j) (u₁ j) (u₂ j)),
            modFinSum_add]
      map_smul := fun u r => by
        rw [← modFinSum_smul]
        exact modFinSum_congr (finFreeMod rT p) (fun j => (finFreeMod rT p).smul_mul (σ₀_gen j) (u j) r)
    }
    have hφ0_σ₀ : ∀ u, (linCombHom rT a).fn (σ₀.fn u) = ψ₀.fn u := by
      intro u
      change (linCombHom rT a).fn (modFinSum (finFreeMod rT p) _) = ψ₀.fn u
      rw [modHom_map_finSum]
      have h1 : modFinSum (finFreeMod rT 1) (fun j =>
          (linCombHom rT a).fn ((finFreeMod rT p).smul (σ₀_gen j) (u j))) =
          modFinSum (finFreeMod rT 1) (fun j => ψ₀.fn ((finFreeMod rT r₀).smul (stdBasis rT j) (u j))) :=
        modFinSum_congr (finFreeMod rT 1) (fun j => by
          rw [(linCombHom rT a).map_smul, hσ₀_gen j, ψ₀.map_smul])
      rw [h1, ← modHom_map_finSum, ← finFreeMod_decomp]
    -- Apply IH to tail map φ_tail ∘ κ₀ : T^{s₀} → T^m
    let φ_sub : RightModHom (finFreeMod rT s₀) (finFreeMod rT m) := {
      fn := fun z i => φ.fn (κ₀.fn z) i.succ
      map_zero := funext (fun i => by rw [κ₀.map_zero, φ.map_zero]; rfl)
      map_add := fun z₁ z₂ => funext (fun i => by rw [κ₀.map_add, φ.map_add]; rfl)
      map_smul := fun z r => funext (fun i => by rw [κ₀.map_smul, φ.map_smul]; rfl)
    }
    rcases ih s₀ φ_sub with ⟨⟨r₁, ψ₁, hψ₁_inj, hψ₁_im⟩, ⟨s₁, κ₁, hκ₁_inj, hκ₁_ker⟩⟩
    -- Build ψ : T^{r₀ + r₁} → T^{m+1}
    let splitL : (Fin (r₀ + r₁) → TwistedElem fk.toRingData n) → (Fin r₀ → TwistedElem fk.toRingData n) :=
      fun z i => z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right r₀ r₁)⟩
    let splitR : (Fin (r₀ + r₁) → TwistedElem fk.toRingData n) → (Fin r₁ → TwistedElem fk.toRingData n) :=
      fun z j => z ⟨r₀ + j.1, Nat.add_lt_add_left j.2 r₀⟩
    let ψ : RightModHom (finFreeMod rT (r₀ + r₁)) (finFreeMod rT (m + 1)) := {
      fn := fun z i =>
        Fin.cases (φ.fn (σ₀.fn (splitL z)) ⟨0, Nat.zero_lt_succ m⟩)
          (fun j => rT.add (φ.fn (σ₀.fn (splitL z)) j.succ) (ψ₁.fn (splitR z) j)) i
      map_zero := funext (fun i => by
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero]
          have hL : splitL (finFreeMod rT (r₀ + r₁)).zero = (finFreeMod rT r₀).zero := rfl
          rw [hL, σ₀.map_zero, φ.map_zero]; rfl
        | succ j =>
          simp only [Fin.cases_succ]
          have hL : splitL (finFreeMod rT (r₀ + r₁)).zero = (finFreeMod rT r₀).zero := rfl
          have hR : splitR (finFreeMod rT (r₀ + r₁)).zero = (finFreeMod rT r₁).zero := rfl
          rw [hL, hR, σ₀.map_zero, φ.map_zero, ψ₁.map_zero]; exact rT.zero_add rT.zero)
      map_add := fun z₁ z₂ => funext (fun i => by
        have hL : splitL ((finFreeMod rT (r₀ + r₁)).add z₁ z₂) =
            (finFreeMod rT r₀).add (splitL z₁) (splitL z₂) := rfl
        have hR : splitR ((finFreeMod rT (r₀ + r₁)).add z₁ z₂) =
            (finFreeMod rT r₁).add (splitR z₁) (splitR z₂) := rfl
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero]
          rw [hL, σ₀.map_add, φ.map_add]; rfl
        | succ j =>
          simp only [Fin.cases_succ]
          rw [hL, hR, σ₀.map_add, φ.map_add, ψ₁.map_add]
          change rT.add (rT.add (φ.fn (σ₀.fn (splitL z₁)) j.succ) (φ.fn (σ₀.fn (splitL z₂)) j.succ))
              (rT.add (ψ₁.fn (splitR z₁) j) (ψ₁.fn (splitR z₂) j)) =
            rT.add (rT.add (φ.fn (σ₀.fn (splitL z₁)) j.succ) (ψ₁.fn (splitR z₁) j))
              (rT.add (φ.fn (σ₀.fn (splitL z₂)) j.succ) (ψ₁.fn (splitR z₂) j))
          rw [rT.add_assoc, ← rT.add_assoc (φ.fn (σ₀.fn (splitL z₂)) j.succ),
              rT.add_comm (φ.fn (σ₀.fn (splitL z₂)) j.succ),
              rT.add_assoc (ψ₁.fn (splitR z₁) j), ← rT.add_assoc])
      map_smul := fun z r => funext (fun i => by
        have hL : splitL ((finFreeMod rT (r₀ + r₁)).smul z r) =
            (finFreeMod rT r₀).smul (splitL z) r := rfl
        have hR : splitR ((finFreeMod rT (r₀ + r₁)).smul z r) =
            (finFreeMod rT r₁).smul (splitR z) r := rfl
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero]
          rw [hL, σ₀.map_smul, φ.map_smul]; rfl
        | succ j =>
          simp only [Fin.cases_succ]
          rw [hL, hR, σ₀.map_smul, φ.map_smul, ψ₁.map_smul]
          exact (rT.right_distrib _ _ r).symm)
    }
    -- Build κ := κ₀ ∘ κ₁ : T^{s₁} → T^p
    let κ : RightModHom (finFreeMod rT s₁) (finFreeMod rT p) := {
      fn := fun z => κ₀.fn (κ₁.fn z)
      map_zero := by rw [κ₁.map_zero, κ₀.map_zero]
      map_add := fun u v => by rw [κ₁.map_add, κ₀.map_add]
      map_smul := fun u r => by rw [κ₁.map_smul, κ₀.map_smul]
    }
    refine ⟨⟨r₀ + r₁, ψ, ?_, ?_⟩, ⟨s₁, κ, fun u v huv => hκ₁_inj u v (hκ₀_inj _ _ huv), ?_⟩⟩
    · -- ψ is injective
      apply modHom_inj_of_ker_zero
      intro z hz
      have h0 : ψ₀.fn (splitL z) = (finFreeMod rT 1).zero := by
        funext i
        have hi0 : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2))
        rw [hi0, ← hφ0_σ₀, ← hφ0_eq]
        exact congrFun hz ⟨0, Nat.zero_lt_succ m⟩
      have hL0 : splitL z = (finFreeMod rT r₀).zero := hψ₀_inj _ _ (by rw [h0, ψ₀.map_zero])
      have h1 : ψ₁.fn (splitR z) = (finFreeMod rT m).zero := by
        funext j
        have hj := congrFun hz j.succ
        dsimp only [ψ] at hj
        rw [Fin.cases_succ, hL0, σ₀.map_zero, φ.map_zero] at hj
        change rT.add rT.zero (ψ₁.fn (splitR z) j) = rT.zero at hj
        rw [rT.zero_add] at hj
        exact hj
      have hR0 : splitR z = (finFreeMod rT r₁).zero := hψ₁_inj _ _ (by rw [h1, ψ₁.map_zero])
      funext idx
      by_cases hlt : idx.1 < r₀
      · exact congrFun hL0 ⟨idx.1, hlt⟩
      · have hge : idx.1 - r₀ < r₁ := by omega
        have h := congrFun hR0 ⟨idx.1 - r₀, hge⟩
        have hidx : (⟨r₀ + (idx.1 - r₀), Nat.add_lt_add_left hge r₀⟩ : Fin (r₀ + r₁)) = idx :=
          Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hlt))
        rw [← hidx]; exact h
    · -- im ψ = im φ
      intro y
      constructor
      · rintro ⟨x, rfl⟩
        rcases (hψ₀_im ((linCombHom rT a).fn x)).mp ⟨x, rfl⟩ with ⟨u, hu⟩
        have hdiff0 : (linCombHom rT a).fn ((finFreeMod rT p).add x ((finFreeMod rT p).neg (σ₀.fn u))) =
            (finFreeMod rT 1).zero := by
          rw [modHom_map_sub, hφ0_σ₀, hu, mod_add_right_neg]
        rcases (hκ₀_ker _).mp hdiff0 with ⟨w, hw⟩
        rcases (hψ₁_im (φ_sub.fn w)).mp ⟨w, rfl⟩ with ⟨v, hv⟩
        let z : Fin (r₀ + r₁) → TwistedElem fk.toRingData n :=
          fun idx => if h : idx.1 < r₀ then u ⟨idx.1, h⟩ else v ⟨idx.1 - r₀, by omega⟩
        have hzL : splitL z = u := funext (fun i => by simp only [splitL, z, i.2, ↓reduceDIte])
        have hzR : splitR z = v := funext (fun j => by
          simp only [splitR, z]
          have hnot : ¬ (r₀ + j.1 < r₀) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (Nat.add_sub_cancel_left r₀ j.1))
        refine ⟨z, funext (fun i => ?_)⟩
        cases i using Fin.cases with
        | zero =>
          dsimp only [ψ]
          rw [Fin.cases_zero, hzL, hφ0_eq, hφ0_σ₀, hu]
          have h0m : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext rfl
          rw [h0m, hφ0_eq]
        | succ j =>
          simp only [ψ, Fin.cases_succ, hzL, hzR, hv]
          change rT.add (φ.fn (σ₀.fn u) j.succ) (φ.fn (κ₀.fn w) j.succ) = φ.fn x j.succ
          rw [hw, modHom_map_sub]
          change rT.add (φ.fn (σ₀.fn u) j.succ) (rT.add (φ.fn x j.succ) (rT.neg (φ.fn (σ₀.fn u) j.succ))) = _
          rw [rT.add_comm (φ.fn x j.succ), ← rT.add_assoc, ring_add_right_neg, rT.zero_add]
      · rintro ⟨z, rfl⟩
        rcases (hψ₁_im (ψ₁.fn (splitR z))).mpr ⟨splitR z, rfl⟩ with ⟨w, hw⟩
        refine ⟨(finFreeMod rT p).add (σ₀.fn (splitL z)) (κ₀.fn w), funext (fun i => ?_)⟩
        rw [φ.map_add]
        cases i using Fin.cases with
        | zero =>
          simp only [ψ, Fin.cases_zero]
          have hk0 : φ.fn (κ₀.fn w) ⟨0, Nat.zero_lt_succ m⟩ = rT.zero := by
            rw [hφ0_eq]
            exact congrFun ((hκ₀_ker (κ₀.fn w)).mpr ⟨w, rfl⟩) ⟨0, Nat.zero_lt_succ 0⟩
          change rT.add (φ.fn (σ₀.fn (splitL z)) ⟨0, Nat.zero_lt_succ m⟩) (φ.fn (κ₀.fn w) ⟨0, Nat.zero_lt_succ m⟩) = _
          rw [hk0, ring_add_zero]
        | succ j =>
          simp only [ψ, Fin.cases_succ]
          have htail : φ.fn (κ₀.fn w) j.succ = ψ₁.fn (splitR z) j := congrFun hw j
          change rT.add (φ.fn (σ₀.fn (splitL z)) j.succ) (φ.fn (κ₀.fn w) j.succ) = _
          rw [htail]
    · -- im κ = ker φ
      intro x
      constructor
      · intro hx
        have hx0 : (linCombHom rT a).fn x = (finFreeMod rT 1).zero := by
          funext i
          have hi0 : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2))
          rw [hi0, ← hφ0_eq]
          exact congrFun hx ⟨0, Nat.zero_lt_succ m⟩
        rcases (hκ₀_ker x).mp hx0 with ⟨w, hw⟩
        have hsub0 : φ_sub.fn w = (finFreeMod rT m).zero := by
          funext j
          change φ.fn (κ₀.fn w) j.succ = rT.zero
          rw [hw]
          exact congrFun hx j.succ
        rcases (hκ₁_ker w).mp hsub0 with ⟨z, hz⟩
        exact ⟨z, by change κ₀.fn (κ₁.fn z) = x; rw [hz, hw]⟩
      · rintro ⟨z, rfl⟩
        funext i
        cases i using Fin.cases with
        | zero =>
          have h0m : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext rfl
          rw [h0m, hφ0_eq]
          exact congrFun ((hκ₀_ker (κ₀.fn (κ₁.fn z))).mpr ⟨κ₁.fn z, rfl⟩) ⟨0, Nat.zero_lt_succ 0⟩
        | succ j =>
          exact congrFun ((hκ₁_ker (κ₁.fn z)).mpr ⟨z, rfl⟩) j

-- Part 2d: Non-Noetherian whenever n ≥ 2
private theorem part2d {k : Type} (fk : FieldData k) {n : Nat}
    (σ : Fin n → RingAut fk.toRingData) (hn : 2 ≤ n) :
    ¬ IsRightNoetherian (twistedRing fk.toRingData n (fun j => (σ j).toHom)) := by
  let σH := fun j => (σ j).toHom
  let rT := twistedRing fk.toRingData n σH
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; exact Nat.zero_ne_one this
  -- Right ideal I = ∑_{j ≥ 0} (e_1^j e_0) T
  let I : TwistedElem fk.toRingData n → Prop := fun x =>
    ∀ w, x.1 w ≠ fk.zero → ∃ (j : Nat) (rest : List (Fin n)), w = List.replicate j i₁ ++ (i₀ :: rest)
  intro hNoeth
  have hI0 : I rT.zero := fun _ h => absurd rfl h
  have hIadd : ∀ a b, I a → I b → I (rT.add a b) := by
    intro a b ha hb w hw
    by_cases haw : a.1 w = fk.zero
    · apply hb w
      intro hbw
      apply hw
      change fk.add (a.1 w) (b.1 w) = fk.zero
      rw [haw, hbw, fk.zero_add]
    · exact ha w haw
  have hImul : ∀ a r, I a → I (rT.mul a r) := by
    intro a r ha w hw
    exact Classical.byContradiction fun hnot => by
      apply hw
      change natSum fk.toRingData (w.length + 1) _ = fk.zero
      rw [natSum_congr fk.toRingData _ (g := fun _ => fk.zero), natSum_zero]
      intro m hm
      by_cases ham : a.1 (w.take m) = fk.zero
      · rw [ham, wordTwist_zero, ring_zero_mul]
      · rcases ha (w.take m) ham with ⟨j, rest, htake⟩
        exfalso
        apply hnot
        refine ⟨j, rest ++ w.drop m, ?_⟩
        calc w = w.take m ++ w.drop m := (List.take_append_drop m w).symm
          _ = (List.replicate j i₁ ++ (i₀ :: rest)) ++ w.drop m := by rw [htake]
          _ = List.replicate j i₁ ++ (i₀ :: (rest ++ w.drop m)) := by rw [List.append_assoc]; rfl
  rcases hNoeth I hI0 hIadd hImul with ⟨q, g, hg⟩
  -- Pick a uniform degree bound M for all g s
  let boundG : Fin q → Nat := fun s => Classical.choose (g s).2
  have hboundG : ∀ s w, boundG s < w.length → (g s).1 w = fk.zero :=
    fun s => Classical.choose_spec (g s).2
  let M : Nat := natFinSum boundG
  have hM : ∀ s, boundG s ≤ M := by
    intro s
    have haux : ∀ {m : Nat} (f : Fin m → Nat) (j : Fin m), f j ≤ natFinSum f := by
      intro m f j
      induction m with
      | zero => exact Fin.elim0 j
      | succ m ih =>
        cases j using Fin.cases with
        | zero =>
          have h0eq : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
          simp only [natFinSum, h0eq]; omega
        | succ j' => have := ih (fun l => f l.succ) j'; simp only [natFinSum]; omega
    exact haux boundG s
  -- Witness element y supported at w* = i₁^{M+1} ++ [i₀]
  let wstar : List (Fin n) := List.replicate (M + 1) i₁ ++ [i₀]
  let y : TwistedElem fk.toRingData n :=
    ⟨fun w => if w = wstar then fk.one else fk.zero,
     ⟨wstar.length, fun w hw => by
       have hne : w ≠ wstar := fun h => by rw [h] at hw; exact Nat.lt_irrefl _ hw
       simp only [hne, ↓reduceIte]⟩⟩
  have hyI : I y := by
    intro w hw
    by_cases heq : w = wstar
    · exact ⟨M + 1, [], heq⟩
    · exfalso; apply hw; simp only [y, heq, ↓reduceIte]
  rcases (hg y).mp hyI with ⟨c, hc⟩
  have hgI : ∀ s, I (g s) := fun s => (hg (g s)).mpr ⟨stdBasis rT s, by
    rw [finSum_single rT s (fun j => rT.mul (g j) (stdBasis rT s j))]
    · simp only [stdBasis, ↓reduceIte, rT.mul_one]
    · intro j hj; simp only [stdBasis, hj, ↓reduceIte, ring_mul_zero]⟩
  have hfinSum_coeff : ∀ {m : Nat} (f : Fin m → TwistedElem fk.toRingData n) (w : List (Fin n)),
      (finSum rT f).1 w = finSum fk.toRingData (fun i => (f i).1 w) := by
    intro m f w
    induction m with
    | zero => rfl
    | succ m ih => simp only [finSum]; exact congrArg (fk.add ((f ⟨0, Nat.zero_lt_succ m⟩).1 w)) (ih (fun j => f j.succ))
  have hcoeff := congrArg (fun (t : TwistedElem fk.toRingData n) => t.1 wstar) hc
  rw [hfinSum_coeff] at hcoeff
  have hR0 : finSum fk.toRingData (fun s => (rT.mul (g s) (c s)).1 wstar) = fk.zero := by
    rw [finSum_congr fk.toRingData (g := fun _ => fk.zero), finSum_zero]
    intro s
    change natSum fk.toRingData (wstar.length + 1) _ = fk.zero
    rw [natSum_congr fk.toRingData _ (g := fun _ => fk.zero), natSum_zero]
    intro m hm
    by_cases hgt : boundG s < m
    · have hlen : (wstar.take m).length = m := List.length_take_of_le (Nat.le_of_lt_succ hm)
      rw [hboundG s (wstar.take m) (by omega), wordTwist_zero, ring_zero_mul]
    · -- m ≤ boundG s ≤ M < M + 1, so wstar.take m = List.replicate m i₁, which has no i₀!
      have hmle : m ≤ M + 1 := by have := hM s; omega
      have htake : wstar.take m = List.replicate m i₁ := by
        simp only [wstar]
        rw [List.take_append_of_le_length (by rw [List.length_replicate]; exact hmle),
            List.take_replicate, Nat.min_eq_left hmle]
      have hgs0 : (g s).1 (wstar.take m) = fk.zero := Classical.byContradiction fun hnz => by
        rcases hgI s (wstar.take m) hnz with ⟨j, rest, hj⟩
        rw [htake] at hj
        have hmem : i₀ ∈ List.replicate m i₁ := by rw [hj]; exact List.mem_append_right _ (List.Mem.head _)
        exact hne01 (List.eq_of_mem_replicate hmem)
      rw [hgs0, wordTwist_zero, ring_zero_mul]
  rw [hR0] at hcoeff
  simp only [y, ↓reduceIte] at hcoeff
  exact fk.one_ne_zero hcoeff

private theorem part2 (k : Type) (fk : FieldData k) (n : Nat)
    (σ : Fin n → RingAut fk.toRingData)
    (rT : RingData (TwistedElem fk.toRingData n))
    (hspec : IsTwistedTensorRing fk.toRingData (fun i => (σ i).toHom) rT) :
    (∀ (m p : Nat) (φ : RightModHom (finFreeMod rT p) (finFreeMod rT m)),
      ∃ (r : Nat) (ψ : RightModHom (finFreeMod rT r) (finFreeMod rT m)),
        (∀ a b, ψ.fn a = ψ.fn b → a = b) ∧
        (∀ y, (∃ x, φ.fn x = y) ↔ (∃ z, ψ.fn z = y))) ∧
    IsRightCoherent rT ∧
    (∀ (m p : Nat) (φ : RightModHom (finFreeMod rT p) (finFreeMod rT m))
       (M : Type) (mM : RightModData (TwistedElem fk.toRingData n) rT M)
       (π : RightModHom (finFreeMod rT m) mM),
      (∀ z, ∃ y, π.fn y = z) →
      (∀ y, π.fn y = mM.zero ↔ ∃ x, φ.fn x = y) →
      HasFinProjRes rT mM 1) ∧
    (2 ≤ n → ¬ IsRightNoetherian rT) := by
  have heq := twistedRing_unique hspec
  subst heq
  refine ⟨fun m p φ => (weak_alg_general fk σ m p φ).1,
    fun p m φ => by
      rcases (weak_alg_general fk σ m p φ).2 with ⟨s, κ, _, hκ⟩
      exact ⟨s, κ, hκ⟩,
    fun m p φ M mM π hπ_surj hπ_ker => by
      rcases (weak_alg_general fk σ m p φ).1 with ⟨r, ψ, hψ_inj, hψ_im⟩
      refine ⟨Fin m → TwistedElem fk.toRingData n, finFreeMod _ m,
        Fin r → TwistedElem fk.toRingData n, finFreeMod _ r,
        ψ, π, finFreeMod_isProjective _ m, hψ_inj, hπ_surj,
        fun k' => (hπ_ker (ψ.fn k')).mpr ((hψ_im (ψ.fn k')).mpr ⟨k', rfl⟩),
        fun y hy => (hψ_im y).mp ((hπ_ker y).mp hy),
        finFreeMod_isProjective _ r⟩,
    part2d fk σ⟩

-- ============================================================================
-- Section 3: Part 3 — Coherence Descent & Non-Coherence Obstruction
-- ============================================================================

private theorem part3a (R : Type) (rR : RingData R) (n : Nat)
    (σ : Fin n → RingHom rR rR)
    (rT : RingData (TwistedElem rR n))
    (hspec : IsTwistedTensorRing rR σ rT)
    (hCoh : IsRightCoherent rT) : IsRightCoherent rR := by
  have heq := twistedRing_unique hspec
  subst heq
  let rT := twistedRing rR n σ
  have hmul_nil : ∀ (a b : TwistedElem rR n), (rT.mul a b).1 [] = rR.mul (a.1 []) (b.1 []) := by
    intro a b
    change rR.add rR.zero (rR.mul (a.1 []) (b.1 [])) = rR.mul (a.1 []) (b.1 [])
    exact rR.zero_add _
  have hfinSum_nil : ∀ {q : Nat} (g : Fin q → TwistedElem rR n),
      (finSum rT g).1 [] = finSum rR (fun i => (g i).1 []) := by
    intro q g
    induction q with
    | zero => rfl
    | succ q ih => simp only [finSum]; exact congrArg (rR.add ((g ⟨0, Nat.zero_lt_succ q⟩).1 [])) (ih _)
  intro p m φ
  -- Lift φ : R^p → R^m to φT : T^p → T^m
  let φT : RightModHom (finFreeMod rT p) (finFreeMod rT m) := {
    fn := fun x j => finSum rT (fun i => rT.mul (twistedScalar rR n (φ.fn (stdBasis rR i) j)) (x i))
    map_zero := funext (fun j => by
      change finSum rT (fun i => rT.mul (twistedScalar rR n (φ.fn (stdBasis rR i) j)) rT.zero) = rT.zero
      rw [finSum_congr rT (fun i => ring_mul_zero rT _), finSum_zero])
    map_add := fun x y => funext (fun j => by
      change finSum rT (fun i => rT.mul (twistedScalar rR n (φ.fn (stdBasis rR i) j)) (rT.add (x i) (y i))) =
        rT.add (finSum rT (fun i => rT.mul (twistedScalar rR n (φ.fn (stdBasis rR i) j)) (x i)))
          (finSum rT (fun i => rT.mul (twistedScalar rR n (φ.fn (stdBasis rR i) j)) (y i)))
      rw [finSum_congr rT (fun i => rT.left_distrib _ _ _), finSum_add])
    map_smul := fun x r => funext (fun j => by
      change finSum rT (fun i => rT.mul (twistedScalar rR n (φ.fn (stdBasis rR i) j)) (rT.mul (x i) r)) =
        rT.mul (finSum rT (fun i => rT.mul (twistedScalar rR n (φ.fn (stdBasis rR i) j)) (x i))) r
      rw [← finSum_mul_right]
      exact finSum_congr rT (fun i => (rT.mul_assoc _ _ _).symm))
  }
  have hφT_nil : ∀ (x : Fin p → TwistedElem rR n) (j : Fin m),
      (φT.fn x j).1 [] = φ.fn (fun i => (x i).1 []) j := by
    intro x j
    change (finSum rT _).1 [] = _
    rw [hfinSum_nil]
    have hx := congrArg (fun z => φ.fn z j) (finFreeMod_decomp rR (fun i => (x i).1 []))
    rw [modHom_map_finSum] at hx
    have heval : ∀ {q : Nat} (g : Fin q → Fin m → R),
        (modFinSum (finFreeMod rR m) g) j = finSum rR (fun i => g i j) := by
      intro q g
      induction q with
      | zero => rfl
      | succ q ih => simp only [modFinSum, finSum]; exact congrArg (rR.add _) (ih _)
    rw [heval] at hx
    rw [hx]
    apply finSum_congr
    intro i
    rw [hmul_nil, φ.map_smul]; rfl
  rcases hCoh p m φT with ⟨q, ψT, hψT⟩
  -- Restrict ψT : T^q → T^p to degree 0: ψ : R^q → R^p
  let ψ : RightModHom (finFreeMod rR q) (finFreeMod rR p) := {
    fn := fun y i => (ψT.fn (fun j => twistedScalar rR n (y j)) i).1 []
    map_zero := funext (fun i => by
      change (ψT.fn (fun _ : Fin q => twistedScalar rR n rR.zero) i).1 [] = rR.zero
      have h0 : (fun _ : Fin q => twistedScalar rR n rR.zero) = (finFreeMod rT q).zero :=
        funext (fun _ => (twistedScalarHom rR n σ).map_zero)
      rw [h0, ψT.map_zero]; rfl)
    map_add := fun y₁ y₂ => funext (fun i => by
      change (ψT.fn (fun j => twistedScalar rR n (rR.add (y₁ j) (y₂ j))) i).1 [] = _
      have ha : (fun j => twistedScalar rR n (rR.add (y₁ j) (y₂ j))) =
          (finFreeMod rT q).add (fun j => twistedScalar rR n (y₁ j)) (fun j => twistedScalar rR n (y₂ j)) :=
        funext (fun j => (twistedScalarHom rR n σ).map_add (y₁ j) (y₂ j))
      rw [ha, ψT.map_add]; rfl)
    map_smul := fun y r => funext (fun i => by
      change (ψT.fn (fun j => twistedScalar rR n (rR.mul (y j) r)) i).1 [] = _
      have hs : (fun j => twistedScalar rR n (rR.mul (y j) r)) =
          (finFreeMod rT q).smul (fun j => twistedScalar rR n (y j)) (twistedScalar rR n r) :=
        funext (fun j => (twistedScalarHom rR n σ).map_mul (y j) r)
      rw [hs, ψT.map_smul]
      exact hmul_nil _ _)
  }
  have hψT_nil : ∀ (yT : Fin q → TwistedElem rR n) (i : Fin p),
      (ψT.fn yT i).1 [] = ψ.fn (fun j => (yT j).1 []) i := by
    intro yT i
    have hy1 := congrArg (fun z => (ψT.fn z i).1 []) (finFreeMod_decomp rT yT)
    have hy2 := congrArg (fun z => (ψT.fn z i).1 [])
      (finFreeMod_decomp rT (fun j => twistedScalar rR n ((yT j).1 [])))
    rw [modHom_map_finSum] at hy1 hy2
    have heval : ∀ {k : Nat} (g : Fin k → Fin p → TwistedElem rR n),
        ((modFinSum (finFreeMod rT p) g) i).1 [] = finSum rR (fun j => (g j i).1 []) := by
      intro k g
      induction k with
      | zero => rfl
      | succ k ih => simp only [modFinSum, finSum]; exact congrArg (rR.add ((g ⟨0, Nat.zero_lt_succ k⟩ i).1 [])) (ih _)
    rw [heval] at hy1 hy2
    change (ψT.fn yT i).1 [] = (ψT.fn (fun j => twistedScalar rR n ((yT j).1 [])) i).1 []
    rw [hy1, hy2]
    apply finSum_congr
    intro j
    rw [ψT.map_smul, ψT.map_smul]
    change (rT.mul _ _).1 [] = (rT.mul _ _).1 []
    rw [hmul_nil, hmul_nil]; rfl
  refine ⟨q, ψ, fun x => ?_⟩
  constructor
  · intro hx
    have hxT : φT.fn (fun i => twistedScalar rR n (x i)) = (finFreeMod rT m).zero := by
      funext j
      apply twistedElem_ext
      intro w
      cases w with
      | nil => rw [hφT_nil]; exact congrFun hx j
      | cons a rest =>
        change (finSum rT _).1 (a :: rest) = rR.zero
        have hfinSum_w : ∀ {k : Nat} (g : Fin k → TwistedElem rR n),
            (finSum rT g).1 (a :: rest) = finSum rR (fun i => (g i).1 (a :: rest)) := by
          intro k g
          induction k with
          | zero => rfl
          | succ k ih => simp only [finSum]; exact congrArg (rR.add _) (ih _)
        rw [hfinSum_w]
        rw [finSum_congr rR (g := fun _ => rR.zero), finSum_zero]
        intro i
        have hsc : rT.mul (twistedScalar rR n (φ.fn (stdBasis rR i) j)) (twistedScalar rR n (x i)) =
            twistedScalar rR n (rR.mul (φ.fn (stdBasis rR i) j) (x i)) :=
          ((twistedScalarHom rR n σ).map_mul _ _).symm
        rw [hsc]; rfl
    rcases (hψT _).mp hxT with ⟨yT, hyT⟩
    refine ⟨fun j => (yT j).1 [], funext (fun i => ?_)⟩
    rw [← hψT_nil yT i, hyT]; rfl
  · rintro ⟨y, rfl⟩
    have h0 : φT.fn (ψT.fn (fun j => twistedScalar rR n (y j))) = (finFreeMod rT m).zero :=
      (hψT _).mpr ⟨fun j => twistedScalar rR n (y j), rfl⟩
    funext j
    have hj := congrArg (fun (t : TwistedElem rR n) => t.1 []) (congrFun h0 j)
    rw [hφT_nil] at hj
    exact hj

-- Non-coherent commutative ring R_nc = F_2[x, y_0, y_1, ...] / (x y_i = 0, y_i y_j = 0)
private abbrev FinBoolSeq := { f : Nat → Bool // ∃ N : Nat, ∀ k, N < k → f k = false }

private def seqZero : FinBoolSeq := ⟨fun _ => false, ⟨0, fun _ _ => rfl⟩⟩

private def seqAdd (a b : FinBoolSeq) : FinBoolSeq :=
  ⟨fun k => xor (a.1 k) (b.1 k), by
    rcases a.2 with ⟨Na, hNa⟩
    rcases b.2 with ⟨Nb, hNb⟩
    refine ⟨Na + Nb, fun k hk => ?_⟩
    dsimp only
    rw [hNa k (by omega), hNb k (by omega)]; rfl⟩

private def boolNatSum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, f => xor (boolNatSum k f) (f k)

private theorem boolNatSum_false : ∀ k, boolNatSum k (fun _ => false) = false
  | 0 => rfl
  | k + 1 => by simp only [boolNatSum, boolNatSum_false k, Bool.xor_false]

private theorem boolNatSum_congr : ∀ k {f g : Nat → Bool},
    (∀ i, i < k → f i = g i) → boolNatSum k f = boolNatSum k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [boolNatSum, boolNatSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h k (Nat.lt_succ_self k)]

private theorem boolNatSum_xor : ∀ k (f g : Nat → Bool),
    boolNatSum k (fun i => xor (f i) (g i)) = xor (boolNatSum k f) (boolNatSum k g)
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [boolNatSum, boolNatSum_xor k f g]
    cases boolNatSum k f <;> cases boolNatSum k g <;> cases f k <;> cases g k <;> rfl

private theorem boolNatSum_and_left : ∀ k (a : Bool) (f : Nat → Bool),
    boolNatSum k (fun i => a && f i) = (a && boolNatSum k f)
  | 0, a, _ => by cases a <;> rfl
  | k + 1, a, f => by
    simp only [boolNatSum, boolNatSum_and_left k a f]
    cases a <;> cases boolNatSum k f <;> cases f k <;> rfl

private theorem boolNatSum_and_right : ∀ k (f : Nat → Bool) (a : Bool),
    boolNatSum k (fun i => f i && a) = (boolNatSum k f && a)
  | 0, _, a => by cases a <;> rfl
  | k + 1, f, a => by
    simp only [boolNatSum, boolNatSum_and_right k f a]
    cases a <;> cases boolNatSum k f <;> cases f k <;> rfl

private theorem boolNatSum_tri_swap : ∀ (L : Nat) (F : Nat → Nat → Bool),
    boolNatSum (L + 1) (fun k => boolNatSum (k + 1) (fun j => F j k)) =
      boolNatSum (L + 1) (fun j => boolNatSum (L - j + 1) (fun m => F j (j + m)))
  | 0, F => by simp only [boolNatSum, Nat.sub_zero, Nat.add_zero, Bool.false_xor]
  | L + 1, F => by
    have hsplit : boolNatSum (L + 2) (fun k => boolNatSum (k + 1) (fun j => F j k)) =
        xor (boolNatSum (L + 1) (fun k => boolNatSum (k + 1) (fun j => F j k)))
          (boolNatSum (L + 2) (fun j => F j (L + 1))) := rfl
    rw [hsplit, boolNatSum_tri_swap L F]
    have hR : boolNatSum (L + 2) (fun j => boolNatSum (L + 1 - j + 1) (fun m => F j (j + m))) =
        xor (boolNatSum (L + 1) (fun j => boolNatSum (L + 1 - j + 1) (fun m => F j (j + m))))
          (F (L + 1) (L + 1)) := by
      simp only [boolNatSum, Nat.sub_self, Nat.add_zero, Bool.false_xor]
    rw [hR]
    have hstep : boolNatSum (L + 1) (fun j => boolNatSum (L + 1 - j + 1) (fun m => F j (j + m))) =
        xor (boolNatSum (L + 1) (fun j => boolNatSum (L - j + 1) (fun m => F j (j + m))))
          (boolNatSum (L + 1) (fun j => F j (L + 1))) := by
      rw [← boolNatSum_xor]
      apply boolNatSum_congr
      intro j hj
      have h1 : L + 1 - j = (L - j) + 1 := by omega
      rw [h1]
      simp only [boolNatSum]
      have h2 : j + (L - j + 1) = L + 1 := by omega
      rw [h2]
    rw [hstep, Bool.xor_assoc]
    rfl

private theorem boolNatSum_rev : ∀ (L : Nat) (f : Nat → Bool),
    boolNatSum (L + 1) (fun k => f (L - k)) = boolNatSum (L + 1) f := by
  intro L
  induction L with
  | zero => intro f; simp only [boolNatSum, Nat.sub_zero]
  | succ L ih =>
    intro f
    have hL : boolNatSum (L + 2) (fun k => f (L + 1 - k)) =
        xor (boolNatSum (L + 1) (fun k => f (L + 1 - k))) (f 0) := by
      simp only [boolNatSum, Nat.sub_self]
    rw [hL]
    have h1 : boolNatSum (L + 1) (fun k => f (L + 1 - k)) =
        boolNatSum (L + 1) (fun k => f (k + 1)) := by
      have := ih (fun k => f (k + 1))
      rw [← this]
      apply boolNatSum_congr
      intro k hk
      congr 1; omega
    rw [h1]
    have hshift : ∀ M (g : Nat → Bool), xor (boolNatSum M (fun k => g (k + 1))) (g 0) =
        boolNatSum (M + 1) g := by
      intro M g
      induction M with
      | zero => simp only [boolNatSum, Bool.false_xor]
      | succ M ihM =>
        change xor (xor (boolNatSum M (fun k => g (k + 1))) (g (M + 1))) (g 0) =
          xor (boolNatSum (M + 1) g) (g (M + 1))
        rw [← ihM]
        cases boolNatSum M (fun k => g (k + 1)) <;> cases g (M + 1) <;> cases g 0 <;> rfl
    exact hshift (L + 1) f

private def polyMul (p q : FinBoolSeq) : FinBoolSeq :=
  ⟨fun n => boolNatSum (n + 1) (fun k => p.1 k && q.1 (n - k)), by
    rcases p.2 with ⟨Np, hNp⟩
    rcases q.2 with ⟨Nq, hNq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    dsimp only
    rw [boolNatSum_congr (n + 1) (g := fun _ => false), boolNatSum_false]
    intro k _
    by_cases hkp : Np < k
    · rw [hNp k hkp]; rfl
    · rw [hNq (n - k) (by omega), Bool.and_false]⟩

private def seqScale : Bool → FinBoolSeq → FinBoolSeq
  | true, s => s
  | false, _ => seqZero

private def ncRing : RingData (FinBoolSeq × FinBoolSeq) where
  zero := (seqZero, seqZero)
  one := (⟨fun k => k == 0, ⟨0, fun k hk => by cases k with | zero => exact absurd hk (Nat.lt_irrefl 0) | succ _ => rfl⟩⟩, seqZero)
  add := fun a b => (seqAdd a.1 b.1, seqAdd a.2 b.2)
  neg := fun a => a
  mul := fun a b => (polyMul a.1 b.1, seqAdd (seqScale (a.1.1 0) b.2) (seqScale (b.1.1 0) a.2))
  add_assoc := fun a b c => Prod.ext
    (Subtype.ext (funext (fun k => Bool.xor_assoc (a.1.1 k) (b.1.1 k) (c.1.1 k))))
    (Subtype.ext (funext (fun k => Bool.xor_assoc (a.2.1 k) (b.2.1 k) (c.2.1 k))))
  add_comm := fun a b => Prod.ext
    (Subtype.ext (funext (fun k => Bool.xor_comm (a.1.1 k) (b.1.1 k))))
    (Subtype.ext (funext (fun k => Bool.xor_comm (a.2.1 k) (b.2.1 k))))
  zero_add := fun a => Prod.ext
    (Subtype.ext (funext (fun k => Bool.false_xor (a.1.1 k))))
    (Subtype.ext (funext (fun k => Bool.false_xor (a.2.1 k))))
  add_left_neg := fun a => Prod.ext
    (Subtype.ext (funext (fun k => Bool.xor_self (a.1.1 k))))
    (Subtype.ext (funext (fun k => Bool.xor_self (a.2.1 k))))
  mul_assoc := fun a b c => Prod.ext
    (Subtype.ext (funext (fun n => by
      change boolNatSum (n + 1) (fun k => boolNatSum (k + 1) (fun j => a.1.1 j && b.1.1 (k - j)) && c.1.1 (n - k)) =
        boolNatSum (n + 1) (fun j => a.1.1 j && boolNatSum (n - j + 1) (fun m => b.1.1 m && c.1.1 (n - j - m)))
      have h1 : boolNatSum (n + 1) (fun k => boolNatSum (k + 1) (fun j => a.1.1 j && b.1.1 (k - j)) && c.1.1 (n - k)) =
          boolNatSum (n + 1) (fun k => boolNatSum (k + 1) (fun j => (a.1.1 j && b.1.1 (k - j)) && c.1.1 (n - k))) :=
        boolNatSum_congr (n + 1) (fun k _ => (boolNatSum_and_right (k + 1) _ _).symm)
      rw [h1, boolNatSum_tri_swap]
      apply boolNatSum_congr
      intro j _
      rw [← boolNatSum_and_left]
      apply boolNatSum_congr
      intro m _
      have hsub1 : j + m - j = m := Nat.add_sub_cancel_left j m
      have hsub2 : n - (j + m) = n - j - m := (Nat.sub_sub n j m).symm
      rw [hsub1, hsub2, Bool.and_assoc])))
    (Subtype.ext (funext (fun k => by
      have h0 : (polyMul a.1 b.1).1 0 = (a.1.1 0 && b.1.1 0) := by
        simp only [polyMul, boolNatSum, Nat.sub_self, Bool.false_xor]
      have h0' : (polyMul b.1 c.1).1 0 = (b.1.1 0 && c.1.1 0) := by
        simp only [polyMul, boolNatSum, Nat.sub_self, Bool.false_xor]
      change xor ((seqScale ((polyMul a.1 b.1).1 0) c.2).1 k)
          ((seqScale (c.1.1 0) (seqAdd (seqScale (a.1.1 0) b.2) (seqScale (b.1.1 0) a.2))).1 k) =
        xor ((seqScale (a.1.1 0) (seqAdd (seqScale (b.1.1 0) c.2) (seqScale (c.1.1 0) b.2))).1 k)
          ((seqScale ((polyMul b.1 c.1).1 0) a.2).1 k)
      rw [h0, h0']
      cases a.1.1 0 <;> cases b.1.1 0 <;> cases c.1.1 0 <;>
        simp only [seqScale, seqAdd, seqZero, Bool.false_and, Bool.true_and, Bool.false_xor,
            Bool.xor_false, Bool.xor_assoc])))
  one_mul := fun a => Prod.ext
    (Subtype.ext (funext (fun n => by
      change boolNatSum (n + 1) (fun k => (k == 0) && a.1.1 (n - k)) = a.1.1 n
      have h1 : ∀ M, boolNatSum (M + 1) (fun k => (k == 0) && a.1.1 (n - k)) = a.1.1 n := by
        intro M
        induction M with
        | zero =>
          change xor false ((0 == 0) && a.1.1 (n - 0)) = a.1.1 n
          simp only [Nat.sub_zero, beq_self_eq_true, Bool.true_and, Bool.false_xor]
        | succ M ih =>
          have hne : (M + 1 == 0) = false := beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero M)
          change xor (boolNatSum (M + 1) (fun k => (k == 0) && a.1.1 (n - k))) ((M + 1 == 0) && a.1.1 (n - (M + 1))) = a.1.1 n
          rw [ih, hne, Bool.false_and, Bool.xor_false]
      exact h1 n)))
    (Subtype.ext (funext (fun k => by
      change xor (a.2.1 k) ((seqScale (a.1.1 0) seqZero).1 k) = a.2.1 k
      cases a.1.1 0 <;> simp only [seqScale, seqZero, Bool.xor_false])))
  mul_one := fun a => Prod.ext
    (Subtype.ext (funext (fun n => by
      change boolNatSum (n + 1) (fun k => a.1.1 k && (n - k == 0)) = a.1.1 n
      have h1 : boolNatSum n (fun k => a.1.1 k && (n - k == 0)) = false := by
        rw [boolNatSum_congr n (g := fun _ => false), boolNatSum_false]
        intro k hk
        have hne : (n - k == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [hne, Bool.and_false]
      simp only [boolNatSum, h1, Nat.sub_self, beq_self_eq_true, Bool.and_true, Bool.false_xor])))
    (Subtype.ext (funext (fun k => by
      change xor ((seqScale (a.1.1 0) seqZero).1 k) (a.2.1 k) = a.2.1 k
      cases a.1.1 0 <;> simp only [seqScale, seqZero, Bool.false_xor])))
  left_distrib := fun a b c => Prod.ext
    (Subtype.ext (funext (fun n => by
      change boolNatSum (n + 1) (fun k => a.1.1 k && xor (b.1.1 (n - k)) (c.1.1 (n - k))) =
        xor (boolNatSum (n + 1) (fun k => a.1.1 k && b.1.1 (n - k)))
          (boolNatSum (n + 1) (fun k => a.1.1 k && c.1.1 (n - k)))
      rw [← boolNatSum_xor]
      exact boolNatSum_congr (n + 1) (fun k _ => by
        cases a.1.1 k <;> cases b.1.1 (n - k) <;> cases c.1.1 (n - k) <;> rfl))))
    (Subtype.ext (funext (fun k => by
      change xor ((seqScale (a.1.1 0) (seqAdd b.2 c.2)).1 k)
          ((seqScale (xor (b.1.1 0) (c.1.1 0)) a.2).1 k) =
        xor (xor ((seqScale (a.1.1 0) b.2).1 k) ((seqScale (b.1.1 0) a.2).1 k))
          (xor ((seqScale (a.1.1 0) c.2).1 k) ((seqScale (c.1.1 0) a.2).1 k))
      cases a.1.1 0 <;> cases b.1.1 0 <;> cases c.1.1 0 <;>
        simp only [seqScale, seqAdd, seqZero, Bool.false_xor, Bool.xor_false, Bool.xor_self] <;>
        cases a.2.1 k <;> cases b.2.1 k <;> cases c.2.1 k <;> rfl)))
  right_distrib := fun a b c => Prod.ext
    (Subtype.ext (funext (fun n => by
      change boolNatSum (n + 1) (fun k => xor (a.1.1 k) (b.1.1 k) && c.1.1 (n - k)) =
        xor (boolNatSum (n + 1) (fun k => a.1.1 k && c.1.1 (n - k)))
          (boolNatSum (n + 1) (fun k => b.1.1 k && c.1.1 (n - k)))
      rw [← boolNatSum_xor]
      exact boolNatSum_congr (n + 1) (fun k _ => by
        cases a.1.1 k <;> cases b.1.1 k <;> cases c.1.1 (n - k) <;> rfl))))
    (Subtype.ext (funext (fun k => by
      change xor ((seqScale (xor (a.1.1 0) (b.1.1 0)) c.2).1 k)
          ((seqScale (c.1.1 0) (seqAdd a.2 b.2)).1 k) =
        xor (xor ((seqScale (a.1.1 0) c.2).1 k) ((seqScale (c.1.1 0) a.2).1 k))
          (xor ((seqScale (b.1.1 0) c.2).1 k) ((seqScale (c.1.1 0) b.2).1 k))
      cases a.1.1 0 <;> cases b.1.1 0 <;> cases c.1.1 0 <;>
        simp only [seqScale, seqAdd, seqZero, Bool.false_xor, Bool.xor_false, Bool.xor_self] <;>
        cases a.2.1 k <;> cases b.2.1 k <;> cases c.2.1 k <;> rfl)))

private theorem ncRing_comm (a b : FinBoolSeq × FinBoolSeq) :
    ncRing.mul a b = ncRing.mul b a := by
  apply Prod.ext
  · apply Subtype.ext; funext n
    change boolNatSum (n + 1) (fun k => a.1.1 k && b.1.1 (n - k)) =
      boolNatSum (n + 1) (fun k => b.1.1 k && a.1.1 (n - k))
    rw [← boolNatSum_rev n (fun k => b.1.1 k && a.1.1 (n - k))]
    apply boolNatSum_congr
    intro k hk
    have hsub : n - (n - k) = k := Nat.sub_sub_self (Nat.le_of_lt_succ hk)
    rw [hsub, Bool.and_comm]
  · apply Subtype.ext; funext k
    exact Bool.xor_comm _ _

private theorem ncRing_not_coherent : ¬ IsRightCoherent ncRing := by
  intro hCoh
  let xPoly : FinBoolSeq := ⟨fun k => k == 1, ⟨1, fun k hk =>
    beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hk)⟩⟩
  let xElem : FinBoolSeq × FinBoolSeq := (xPoly, seqZero)
  let φ : RightModHom (finFreeMod ncRing 1) (finFreeMod ncRing 1) := {
    fn := fun v _ => ncRing.mul xElem (v ⟨0, Nat.zero_lt_succ 0⟩)
    map_zero := funext (fun _ => ring_mul_zero ncRing xElem)
    map_add := fun a b => funext (fun _ => ncRing.left_distrib xElem _ _)
    map_smul := fun a r => funext (fun _ => (ncRing.mul_assoc xElem _ r).symm)
  }
  rcases hCoh 1 1 φ with ⟨q, ψ, hψ⟩
  let g : Fin q → FinBoolSeq × FinBoolSeq := fun i => ψ.fn (stdBasis ncRing i) ⟨0, Nat.zero_lt_succ 0⟩
  have hg_ker : ∀ i, (g i).1 = seqZero := by
    intro i
    have hker := (hψ (ψ.fn (stdBasis ncRing i))).mpr ⟨stdBasis ncRing i, rfl⟩
    have h0 := congrArg Prod.fst (congrFun hker ⟨0, Nat.zero_lt_succ 0⟩)
    apply Subtype.ext; funext k
    have hk := congrArg (fun (s : FinBoolSeq) => s.1 (k + 1)) h0
    change boolNatSum (k + 2) (fun j => (j == 1) && (g i).1.1 (k + 1 - j)) = false at hk
    have hsingle : boolNatSum (k + 2) (fun j => (j == 1) && (g i).1.1 (k + 1 - j)) = (g i).1.1 k := by
      have htail : ∀ M, 1 < M + 1 →
          boolNatSum (M + 1) (fun j => (j == 1) && (g i).1.1 (k + 1 - j)) = (g i).1.1 (k + 1 - 1) := by
        intro M hM
        induction M with
        | zero => exact absurd hM (by omega)
        | succ M ih =>
          cases M with
          | zero =>
            change xor (xor false ((0 == 1) && (g i).1.1 (k + 1 - 0))) ((1 == 1) && (g i).1.1 (k + 1 - 1)) = _
            have h01 : (0 == 1) = false := rfl
            have h11 : (1 == 1) = true := rfl
            rw [h01, h11]; simp only [Bool.false_and, Bool.false_xor, Bool.true_and]
          | succ M' =>
            have hne : (M' + 2 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
            change xor (boolNatSum (M' + 2) _) ((M' + 2 == 1) && _) = _
            rw [ih (by omega), hne, Bool.false_and, Bool.xor_false]
      have := htail (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at this
      exact this
    rw [hsingle] at hk
    exact hk
  let bound : Fin q → Nat := fun i => Classical.choose (g i).2.2
  have hbound : ∀ i k, bound i < k → (g i).2.1 k = false := fun i => Classical.choose_spec (g i).2.2
  let M : Nat := natFinSum bound
  have hM : ∀ i, bound i ≤ M := by
    intro i
    have haux : ∀ {m : Nat} (f : Fin m → Nat) (j : Fin m), f j ≤ natFinSum f := by
      intro m f j
      induction m with
      | zero => exact Fin.elim0 j
      | succ m ih =>
        cases j using Fin.cases with
        | zero =>
          have h0eq : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
          simp only [natFinSum, h0eq]; omega
        | succ j' => have := ih (fun l => f l.succ) j'; simp only [natFinSum]; omega
    exact haux bound i
  -- Witness element (0, δ_{M+1}) ∈ ker φ
  let ySeq : FinBoolSeq := ⟨fun k => k == M + 1, ⟨M + 1, fun k hk =>
    beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hk)⟩⟩
  let wVec : Fin 1 → FinBoolSeq × FinBoolSeq := fun _ => (seqZero, ySeq)
  have hwKer : φ.fn wVec = (finFreeMod ncRing 1).zero := by
    funext _
    apply Prod.ext
    · apply Subtype.ext; funext k
      change boolNatSum (k + 1) (fun j => (j == 1) && false) = false
      rw [boolNatSum_congr (k + 1) (g := fun _ => false) (fun _ _ => Bool.and_false _), boolNatSum_false]
    · apply Subtype.ext; funext k
      change xor ((seqScale (0 == 1) ySeq).1 k) ((seqScale false seqZero).1 k) = false
      rfl
  rcases (hψ wVec).mp hwKer with ⟨c, hc⟩
  have hdecomp := congrArg (fun z => (ψ.fn z ⟨0, Nat.zero_lt_succ 0⟩).2.1 (M + 1)) (finFreeMod_decomp ncRing c)
  rw [hc, modHom_map_finSum] at hdecomp
  have hsum0 : ((modFinSum (finFreeMod ncRing 1) (fun i =>
      ψ.fn ((finFreeMod ncRing q).smul (stdBasis ncRing i) (c i)))) ⟨0, Nat.zero_lt_succ 0⟩).2.1 (M + 1) = false := by
    have hzero_each : ∀ i : Fin q,
        (ψ.fn ((finFreeMod ncRing q).smul (stdBasis ncRing i) (c i)) ⟨0, Nat.zero_lt_succ 0⟩).2.1 (M + 1) = false := by
      intro i
      rw [ψ.map_smul]
      change xor ((seqScale ((g i).1.1 0) (c i).2).1 (M + 1)) ((seqScale ((c i).1.1 0) (g i).2).1 (M + 1)) = false
      rw [hg_ker i]
      change xor false ((seqScale ((c i).1.1 0) (g i).2).1 (M + 1)) = false
      rw [Bool.false_xor]
      cases (c i).1.1 0
      · rfl
      · exact hbound i (M + 1) (by have := hM i; omega)
    have haux : ∀ {r : Nat} (f : Fin r → Fin 1 → FinBoolSeq × FinBoolSeq),
        (∀ i, (f i ⟨0, Nat.zero_lt_succ 0⟩).2.1 (M + 1) = false) →
        ((modFinSum (finFreeMod ncRing 1) f) ⟨0, Nat.zero_lt_succ 0⟩).2.1 (M + 1) = false := by
      intro r f hf
      induction r with
      | zero => rfl
      | succ r ih =>
        change xor ((f ⟨0, Nat.zero_lt_succ r⟩ ⟨0, Nat.zero_lt_succ 0⟩).2.1 (M + 1))
            ((modFinSum (finFreeMod ncRing 1) (fun j => f j.succ) ⟨0, Nat.zero_lt_succ 0⟩).2.1 (M + 1)) = false
        rw [hf ⟨0, Nat.zero_lt_succ r⟩, ih (fun j => f j.succ) (fun j => hf j.succ)]; rfl
    exact haux _ hzero_each
  rw [hsum0] at hdecomp
  have htrue : (wVec ⟨0, Nat.zero_lt_succ 0⟩).2.1 (M + 1) = true := by
    simp only [wVec, ySeq, beq_self_eq_true]
  rw [htrue] at hdecomp
  exact Bool.noConfusion hdecomp

private theorem part3b :
    ∃ (R : Type) (rR : RingData R),
      (∀ a b, rR.mul a b = rR.mul b a) ∧
      ∀ (n : Nat) (rT : RingData (TwistedElem rR n)),
        IsTwistedTensorRing rR (fun _ => ringHomId rR) rT →
        ¬ IsRightCoherent rT :=
  ⟨FinBoolSeq × FinBoolSeq, ncRing, ncRing_comm,
   fun n rT hspec hCoh => ncRing_not_coherent (part3a _ ncRing n _ rT hspec hCoh)⟩

-- ============================================================================
-- Section 4: Part 4 — Regularity Descent & Noetherian Non-Regularity Obstruction
-- ============================================================================

-- Module list sum & natSum for coinduction
private def modListSum {R M : Type} {rR : RingData R} (mM : RightModData R rR M) : List M → M
  | [] => mM.zero
  | a :: rest => mM.add a (modListSum mM rest)

private theorem modListSum_zero {R M : Type} {rR : RingData R} (mM : RightModData R rR M) :
    ∀ {α : Type} (L : List α), modListSum mM (L.map (fun _ => mM.zero)) = mM.zero
  | _, [] => rfl
  | _, _ :: rest => by simp only [List.map_cons, modListSum, mM.zero_add, modListSum_zero mM rest]

private theorem modListSum_add {R M : Type} {rR : RingData R} (mM : RightModData R rR M) :
    ∀ {α : Type} (L : List α) (f g : α → M),
      modListSum mM (L.map (fun a => mM.add (f a) (g a))) =
        mM.add (modListSum mM (L.map f)) (modListSum mM (L.map g))
  | _, [], _, _ => (mM.zero_add mM.zero).symm
  | _, a :: rest, f, g => by
    simp only [List.map_cons, modListSum, modListSum_add mM rest f g]
    rw [mM.add_assoc, ← mM.add_assoc (g a), mM.add_comm (g a),
        mM.add_assoc (modListSum mM (rest.map f)), ← mM.add_assoc]

private theorem modListSum_smul {R M : Type} {rR : RingData R} (mM : RightModData R rR M) :
    ∀ {α : Type} (L : List α) (f : α → M) (r : R),
      modListSum mM (L.map (fun a => mM.smul (f a) r)) = mM.smul (modListSum mM (L.map f)) r
  | _, [], _, r => (mod_zero_smul mM r).symm
  | _, a :: rest, f, r => by
    simp only [List.map_cons, modListSum, mM.smul_add, modListSum_smul mM rest f r]

private theorem modHom_map_listSum {R M N : Type} {rR : RingData R}
    {mM : RightModData R rR M} {mN : RightModData R rR N} (f : RightModHom mM mN) :
    ∀ (L : List M), f.fn (modListSum mM L) = modListSum mN (L.map f.fn)
  | [] => f.map_zero
  | a :: rest => by simp only [modListSum, List.map_cons, f.map_add, modHom_map_listSum f rest]

private def modNatSum {R M : Type} {rR : RingData R} (mM : RightModData R rR M) :
    Nat → (Nat → M) → M
  | 0, _ => mM.zero
  | k + 1, f => mM.add (modNatSum mM k f) (f k)

private theorem modNatSum_add {R M : Type} {rR : RingData R} (mM : RightModData R rR M) :
    ∀ k (f g : Nat → M),
      modNatSum mM k (fun i => mM.add (f i) (g i)) = mM.add (modNatSum mM k f) (modNatSum mM k g)
  | 0, _, _ => (mM.zero_add mM.zero).symm
  | k + 1, f, g => by
    simp only [modNatSum, modNatSum_add mM k f g]
    rw [mM.add_assoc, ← mM.add_assoc (modNatSum mM k g), mM.add_comm (modNatSum mM k g),
        mM.add_assoc (f k), ← mM.add_assoc]

private theorem modNatSum_smul {R M : Type} {rR : RingData R} (mM : RightModData R rR M) :
    ∀ k (f : Nat → M) (r : R),
      modNatSum mM k (fun i => mM.smul (f i) r) = mM.smul (modNatSum mM k f) r
  | 0, _, r => (mod_zero_smul mM r).symm
  | k + 1, f, r => by simp only [modNatSum, mM.smul_add, modNatSum_smul mM k f r]

private theorem modHom_map_natSum {R M N : Type} {rR : RingData R}
    {mM : RightModData R rR M} {mN : RightModData R rR N} (f : RightModHom mM mN) :
    ∀ k (g : Nat → M), f.fn (modNatSum mM k g) = modNatSum mN k (fun i => f.fn (g i))
  | 0, _ => f.map_zero
  | k + 1, g => by simp only [modNatSum, f.map_add, modHom_map_natSum f k g]

private theorem modHom_ext {R M N : Type} {rR : RingData R}
    {mM : RightModData R rR M} {mN : RightModData R rR N}
    {f g : RightModHom mM mN} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; simp only [RightModHom.mk.injEq]; exact funext h

-- Coinduced right T-module Hom_R(T, A)
private def selfRightMod {R : Type} (rR : RingData R) : RightModData R rR R where
  zero := rR.zero
  add := rR.add
  neg := rR.neg
  smul := rR.mul
  add_assoc := rR.add_assoc
  add_comm := rR.add_comm
  zero_add := rR.zero_add
  add_left_neg := rR.add_left_neg
  smul_add := rR.right_distrib
  add_smul := rR.left_distrib
  smul_mul := fun x r s => (rR.mul_assoc x r s).symm
  smul_one := rR.mul_one

private def coindMod {R A : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingHom rR rR) (mA : RightModData R rR A) :
    RightModData (TwistedElem rR n) (twistedRing rR n σ)
      (RightModHom (restrictMod (twistedScalarHom rR n σ) (selfRightMod (twistedRing rR n σ))) mA) where
  zero := { fn := fun _ => mA.zero, map_zero := rfl,
            map_add := fun _ _ => (mA.zero_add mA.zero).symm,
            map_smul := fun _ r => (mod_zero_smul mA r).symm }
  add := fun f g => {
    fn := fun t => mA.add (f.fn t) (g.fn t)
    map_zero := by rw [f.map_zero, g.map_zero, mA.zero_add]
    map_add := fun a b => by
      rw [f.map_add, g.map_add, mA.add_assoc, ← mA.add_assoc (f.fn b),
          mA.add_comm (f.fn b), mA.add_assoc (g.fn a), ← mA.add_assoc]
    map_smul := fun t r => by rw [f.map_smul, g.map_smul, mA.smul_add]
  }
  neg := fun f => {
    fn := fun t => mA.neg (f.fn t)
    map_zero := by rw [f.map_zero]; exact (mod_neg_unique mA (mA.zero_add mA.zero)).symm
    map_add := fun a b => by
      rw [f.map_add]; symm; apply mod_neg_unique mA
      rw [mA.add_assoc, ← mA.add_assoc (mA.neg (f.fn b)), mA.add_comm (mA.neg (f.fn b)),
          mA.add_assoc (f.fn a), mA.add_left_neg, mod_add_zero, mA.add_left_neg]
    map_smul := fun t r => by rw [f.map_smul, mod_neg_smul]
  }
  smul := fun f s => {
    fn := fun t => f.fn ((twistedRing rR n σ).mul s t)
    map_zero := by
      change f.fn ((twistedRing rR n σ).mul s (twistedRing rR n σ).zero) = mA.zero
      rw [ring_mul_zero]
      exact f.map_zero
    map_add := fun t₁ t₂ => by
      change f.fn ((twistedRing rR n σ).mul s ((twistedRing rR n σ).add t₁ t₂)) = _
      rw [(twistedRing rR n σ).left_distrib]
      exact f.map_add _ _
    map_smul := fun t r => by
      change f.fn ((twistedRing rR n σ).mul s ((twistedRing rR n σ).mul t (twistedScalar rR n r))) = _
      rw [← (twistedRing rR n σ).mul_assoc]
      exact f.map_smul ((twistedRing rR n σ).mul s t) r
  }
  add_assoc := fun _ _ _ => modHom_ext (fun _ => mA.add_assoc _ _ _)
  add_comm := fun _ _ => modHom_ext (fun _ => mA.add_comm _ _)
  zero_add := fun _ => modHom_ext (fun _ => mA.zero_add _)
  add_left_neg := fun _ => modHom_ext (fun _ => mA.add_left_neg _)
  smul_add := fun _ _ _ => modHom_ext (fun _ => rfl)
  add_smul := fun f s₁ s₂ => modHom_ext (fun t => by
    change f.fn ((twistedRing rR n σ).mul ((twistedRing rR n σ).add s₁ s₂) t) =
      mA.add (f.fn ((twistedRing rR n σ).mul s₁ t)) (f.fn ((twistedRing rR n σ).mul s₂ t))
    rw [(twistedRing rR n σ).right_distrib]
    exact f.map_add _ _)
  smul_mul := fun f s₁ s₂ => modHom_ext (fun t => by
    change f.fn ((twistedRing rR n σ).mul ((twistedRing rR n σ).mul s₁ s₂) t) = _
    rw [(twistedRing rR n σ).mul_assoc])
  smul_one := fun f => modHom_ext (fun t => by
    change f.fn ((twistedRing rR n σ).mul (twistedRing rR n σ).one t) = f.fn t
    rw [(twistedRing rR n σ).one_mul])

private theorem restrict_isProjective {R M : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingHom rR rR) (mM : RightModData (TwistedElem rR n) (twistedRing rR n σ) M)
    (hProj : IsProjective (twistedRing rR n σ) mM) :
    IsProjective rR (restrictMod (twistedScalarHom rR n σ) mM) := by
  let rT := twistedRing rR n σ
  let ιR := twistedScalarHom rR n σ
  intro A B mA mB π hπ f
  -- Coinduced surjection π_* : Hom_R(T, A) → Hom_R(T, B)
  let πCoind : RightModHom (coindMod σ mA) (coindMod σ mB) := {
    fn := fun φ => {
      fn := fun t => π.fn (φ.fn t)
      map_zero := by rw [φ.map_zero, π.map_zero]
      map_add := fun a b => by rw [φ.map_add, π.map_add]
      map_smul := fun t r => by rw [φ.map_smul, π.map_smul]
    }
    map_zero := modHom_ext (fun _ => π.map_zero)
    map_add := fun _ _ => modHom_ext (fun _ => π.map_add _ _)
    map_smul := fun _ _ => modHom_ext (fun _ => rfl)
  }
  have hπCoind_surj : ∀ ψ, ∃ φ, πCoind.fn φ = ψ := by
    intro ψ
    let liftW : List (Fin n) → A := fun w =>
      Classical.choose (hπ (ψ.fn (evalWord rT (twistedGen rR) w)))
    have hliftW : ∀ w, π.fn (liftW w) = ψ.fn (evalWord rT (twistedGen rR) w) := fun w =>
      Classical.choose_spec (hπ (ψ.fn (evalWord rT (twistedGen rR) w)))
    have hinvar : ∀ (t : TwistedElem rR n) {N₁ N₂ : Nat},
        (∀ w, N₁ < w.length → t.1 w = rR.zero) →
        (∀ w, N₂ < w.length → t.1 w = rR.zero) →
        modNatSum mA (N₁ + 1) (fun d => modListSum mA ((allWordsOfLen n d).map (fun w => mA.smul (liftW w) (t.1 w)))) =
        modNatSum mA (N₂ + 1) (fun d => modListSum mA ((allWordsOfLen n d).map (fun w => mA.smul (liftW w) (t.1 w)))) := by
      intro t N₁ N₂ hN₁ hN₂
      have hle : ∀ {K₁ K₂ : Nat}, K₁ ≤ K₂ → (∀ w, K₁ < w.length → t.1 w = rR.zero) →
          modNatSum mA (K₁ + 1) (fun d => modListSum mA ((allWordsOfLen n d).map (fun w => mA.smul (liftW w) (t.1 w)))) =
          modNatSum mA (K₂ + 1) (fun d => modListSum mA ((allWordsOfLen n d).map (fun w => mA.smul (liftW w) (t.1 w)))) := by
        intro K₁ K₂ hle hK₁
        induction K₂ with
        | zero => have h0 : K₁ = 0 := Nat.eq_zero_of_le_zero hle; subst h0; rfl
        | succ K₂ ih =>
          by_cases heq : K₁ = K₂ + 1
          · subst heq; rfl
          · rw [ih (by omega)]
            change _ = mA.add _ (modListSum mA _)
            have hz : (allWordsOfLen n (K₂ + 1)).map (fun w => mA.smul (liftW w) (t.1 w)) =
                (allWordsOfLen n (K₂ + 1)).map (fun _ => mA.zero) := by
              apply List.map_congr_left
              intro w hw
              rw [hK₁ w (by rw [(mem_allWordsOfLen n (K₂ + 1) w).mp hw]; omega), mod_smul_zero]
            rw [hz, modListSum_zero, mod_add_zero]
      by_cases h : N₁ ≤ N₂
      · exact hle h hN₁
      · exact (hle (Nat.le_of_not_le h) hN₂).symm
    let φfn : TwistedElem rR n → A := fun t =>
      let N := Classical.choose t.2
      modNatSum mA (N + 1) (fun d => modListSum mA ((allWordsOfLen n d).map (fun w => mA.smul (liftW w) (t.1 w))))
    have hφfn_eq : ∀ (t : TwistedElem rR n) (N : Nat), (∀ w, N < w.length → t.1 w = rR.zero) →
        φfn t = modNatSum mA (N + 1) (fun d => modListSum mA ((allWordsOfLen n d).map (fun w => mA.smul (liftW w) (t.1 w)))) :=
      fun t N hN => hinvar t (Classical.choose_spec t.2) hN
    let φ : RightModHom (restrictMod ιR (selfRightMod rT)) mA := {
      fn := φfn
      map_zero := by
        change φfn rT.zero = mA.zero
        rw [hφfn_eq rT.zero 0 (fun _ _ => rfl)]
        simp only [modNatSum, allWordsOfLen, List.map_cons, List.map_nil, modListSum,
            mA.zero_add, mod_add_zero]
        exact mod_smul_zero mA _
      map_add := fun t₁ t₂ => by
        rcases t₁.2 with ⟨N₁, hN₁⟩
        rcases t₂.2 with ⟨N₂, hN₂⟩
        let N := N₁ + N₂
        have h1 : ∀ w, N < w.length → t₁.1 w = rR.zero := fun w hw => hN₁ w (by omega)
        have h2 : ∀ w, N < w.length → t₂.1 w = rR.zero := fun w hw => hN₂ w (by omega)
        have h12 : ∀ w, N < w.length → (rT.add t₁ t₂).1 w = rR.zero :=
          fun w hw => by change rR.add (t₁.1 w) (t₂.1 w) = rR.zero; rw [h1 w hw, h2 w hw, rR.zero_add]
        change φfn (rT.add t₁ t₂) = mA.add (φfn t₁) (φfn t₂)
        rw [hφfn_eq (rT.add t₁ t₂) N h12, hφfn_eq t₁ N h1, hφfn_eq t₂ N h2, ← modNatSum_add]
        have hcongr : ∀ k (f₁ f₂ : Nat → A), (∀ d, d < k → f₁ d = f₂ d) → modNatSum mA k f₁ = modNatSum mA k f₂ := by
          intro k f₁ f₂ hc
          induction k with
          | zero => rfl
          | succ k ih => simp only [modNatSum, ih (fun d hd => hc d (Nat.lt_succ_of_lt hd)), hc k (Nat.lt_succ_self k)]
        apply hcongr
        intro d _
        rw [← modListSum_add]
        congr 1
        apply List.map_congr_left
        intro w _
        exact mA.add_smul (liftW w) (t₁.1 w) (t₂.1 w)
      map_smul := fun t r => by
        rcases t.2 with ⟨N, hN⟩
        have htr : ∀ w, (rT.mul t (twistedScalar rR n r)).1 w = rR.mul (t.1 w) r := by
          intro w
          change natSum rR (w.length + 1) _ = rR.mul (t.1 w) r
          rw [natSum_single rR (w.length + 1) w.length _ (Nat.lt_succ_self _)]
          · simp only [List.take_length, List.drop_length, wordTwist, twistedScalar]
          · intro k hk hne
            cases hd : w.drop k with
            | nil =>
              have h1 : (w.drop k).length = 0 := by rw [hd]; rfl
              have h2 : (w.drop k).length = w.length - k := List.length_drop
              omega
            | cons _ _ => exact ring_mul_zero rR _
        have hNr : ∀ w, N < w.length → (rT.mul t (twistedScalar rR n r)).1 w = rR.zero :=
          fun w hw => by rw [htr w, hN w hw, ring_zero_mul]
        change φfn (rT.mul t (twistedScalar rR n r)) = mA.smul (φfn t) r
        rw [hφfn_eq (rT.mul t (twistedScalar rR n r)) N hNr, hφfn_eq t N hN, ← modNatSum_smul]
        have hcongr : ∀ k (f₁ f₂ : Nat → A), (∀ d, d < k → f₁ d = f₂ d) → modNatSum mA k f₁ = modNatSum mA k f₂ := by
          intro k f₁ f₂ hc
          induction k with
          | zero => rfl
          | succ k ih => simp only [modNatSum, ih (fun d hd => hc d (Nat.lt_succ_of_lt hd)), hc k (Nat.lt_succ_self k)]
        apply hcongr
        intro d _
        rw [← modListSum_smul]
        congr 1
        apply List.map_congr_left
        intro w _
        rw [htr w, mA.smul_mul]
    }
    refine ⟨φ, modHom_ext (fun t => ?_)⟩
    rcases t.2 with ⟨N, hN⟩
    change π.fn (φfn t) = ψ.fn t
    rw [hφfn_eq t N hN, modHom_map_natSum]
    have hdecomp := congrArg ψ.fn (twistedElem_decomp rR n σ t hN)
    have hψ_nat : ∀ k (g : Nat → TwistedElem rR n),
        ψ.fn (natSum rT k g) = modNatSum mB k (fun d => ψ.fn (g d)) := by
      intro k g
      induction k with
      | zero => exact ψ.map_zero
      | succ k ih =>
        change ψ.fn (rT.add (natSum rT k g) (g k)) = mB.add (modNatSum mB k (fun d => ψ.fn (g d))) (ψ.fn (g k))
        exact (ψ.map_add _ _).trans (congrArg (fun z => mB.add z (ψ.fn (g k))) ih)
    have hψ_list : ∀ (L : List (TwistedElem rR n)),
        ψ.fn (ringListSum rT L) = modListSum mB (L.map ψ.fn) := by
      intro L
      induction L with
      | nil => exact ψ.map_zero
      | cons a rest ih =>
        change ψ.fn (rT.add a (ringListSum rT rest)) = mB.add (ψ.fn a) (modListSum mB (rest.map ψ.fn))
        exact (ψ.map_add _ _).trans (congrArg (mB.add (ψ.fn a)) ih)
    rw [hψ_nat] at hdecomp
    rw [hdecomp]
    have hcongr : ∀ k (f₁ f₂ : Nat → B), (∀ d, d < k → f₁ d = f₂ d) → modNatSum mB k f₁ = modNatSum mB k f₂ := by
      intro k f₁ f₂ hc
      induction k with
      | zero => rfl
      | succ k ih => simp only [modNatSum, ih (fun d hd => hc d (Nat.lt_succ_of_lt hd)), hc k (Nat.lt_succ_self k)]
    apply hcongr
    intro d _
    rw [modHom_map_listSum, hψ_list, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro w _
    change π.fn (mA.smul (liftW w) (t.1 w)) =
      ψ.fn (rT.mul (evalWord rT (twistedGen rR) w) (twistedScalar rR n (t.1 w)))
    rw [π.map_smul, hliftW w]
    exact (ψ.map_smul (evalWord rT (twistedGen rR) w) (t.1 w)).symm
  -- Adjoint T-linear map fT : mM → coindMod σ mB
  let fT : RightModHom mM (coindMod σ mB) := {
    fn := fun x => {
      fn := fun t => f.fn (mM.smul x t)
      map_zero := by
        change f.fn (mM.smul x rT.zero) = mB.zero
        rw [mod_smul_zero]
        exact f.map_zero
      map_add := fun t₁ t₂ => by
        change f.fn (mM.smul x (rT.add t₁ t₂)) = mB.add (f.fn (mM.smul x t₁)) (f.fn (mM.smul x t₂))
        rw [mM.add_smul]
        exact f.map_add _ _
      map_smul := fun t r => by
        change f.fn (mM.smul x (rT.mul t (ιR.fn r))) = _
        rw [mM.smul_mul]
        exact f.map_smul (mM.smul x t) r
    }
    map_zero := modHom_ext (fun t => by
      change f.fn (mM.smul mM.zero t) = mB.zero
      rw [mod_zero_smul]
      exact f.map_zero)
    map_add := fun x y => modHom_ext (fun t => by
      change f.fn (mM.smul (mM.add x y) t) = mB.add (f.fn (mM.smul x t)) (f.fn (mM.smul y t))
      rw [mM.smul_add]
      exact f.map_add _ _)
    map_smul := fun x s => modHom_ext (fun t => by
      change f.fn (mM.smul (mM.smul x s) t) = f.fn (mM.smul x (rT.mul s t))
      rw [mM.smul_mul])
  }
  rcases hProj (coindMod σ mA) (coindMod σ mB) πCoind hπCoind_surj fT with ⟨gT, hgT⟩
  let g : RightModHom (restrictMod ιR mM) mA := {
    fn := fun x => (gT.fn x).fn rT.one
    map_zero := by
      change (gT.fn mM.zero).fn rT.one = mA.zero
      rw [gT.map_zero]; rfl
    map_add := fun x y => by
      change (gT.fn (mM.add x y)).fn rT.one = _
      rw [gT.map_add]; rfl
    map_smul := fun x r => by
      change (gT.fn (mM.smul x (ιR.fn r))).fn rT.one = _
      rw [gT.map_smul]
      change (gT.fn x).fn (rT.mul (ιR.fn r) rT.one) = _
      rw [rT.mul_one, ← rT.one_mul (ιR.fn r)]
      exact (gT.fn x).map_smul rT.one r
  }
  refine ⟨g, fun x => ?_⟩
  have h1 := congrArg (fun (φ : RightModHom (restrictMod ιR (selfRightMod rT)) mB) => φ.fn rT.one) (hgT x)
  change π.fn ((gT.fn x).fn rT.one) = f.fn (mM.smul x rT.one) at h1
  rw [mM.smul_one] at h1
  exact h1

private theorem part4a (R : Type) (rR : RingData R) (n : Nat)
    (σ : Fin n → RingHom rR rR)
    (rT : RingData (TwistedElem rR n)) (ιR : RingHom rR rT)
    (hspec : IsTwistedTensorRing rR σ rT)
    (hι : ∀ r, ιR.fn r = twistedScalar rR n r)
    (M : Type) (mM : RightModData (TwistedElem rR n) rT M) (d : Nat)
    (hRes : HasFinProjRes rT mM d) :
    HasFinProjRes rR (restrictMod ιR mM) d := by
  have heq := twistedRing_unique hspec
  subst heq
  have hι_eq : ιR = twistedScalarHom rR n σ := by
    cases ιR; simp only [twistedScalarHom, RingHom.mk.injEq]; exact funext hι
  subst hι_eq
  induction d generalizing M mM with
  | zero =>
    intro A B mA mB π hπ f
    exact restrict_isProjective σ mM hRes mA mB π hπ f
  | succ d ih =>
    rcases hRes with ⟨P, mP, K, mK, ι, π, hP, hι_inj, hπ_surj, hcomp, hex, hK⟩
    let ι' : RightModHom (restrictMod (twistedScalarHom rR n σ) mK)
        (restrictMod (twistedScalarHom rR n σ) mP) := {
      fn := ι.fn, map_zero := ι.map_zero, map_add := ι.map_add,
      map_smul := fun x r => ι.map_smul x (twistedScalar rR n r)
    }
    let π' : RightModHom (restrictMod (twistedScalarHom rR n σ) mP)
        (restrictMod (twistedScalarHom rR n σ) mM) := {
      fn := π.fn, map_zero := π.map_zero, map_add := π.map_add,
      map_smul := fun x r => π.map_smul x (twistedScalar rR n r)
    }
    exact ⟨P, restrictMod _ mP, K, restrictMod _ mK, ι', π',
      restrict_isProjective σ mP hP, hι_inj, hπ_surj, hcomp, hex, ih K mK hK⟩

-- Part 4b: F_2[ε]/(ε^2) commutative Noetherian ring with non-regular T_R(R^n)
private def dualF2Ring : RingData (Bool × Bool) where
  zero := (false, false)
  one := (true, false)
  add := fun a b => (xor a.1 b.1, xor a.2 b.2)
  neg := fun a => a
  mul := fun a b => (a.1 && b.1, xor (a.1 && b.2) (a.2 && b.1))
  add_assoc := fun a b c => by cases a.1 <;> cases a.2 <;> cases b.1 <;> cases b.2 <;> cases c.1 <;> cases c.2 <;> rfl
  add_comm := fun a b => by cases a.1 <;> cases a.2 <;> cases b.1 <;> cases b.2 <;> rfl
  zero_add := fun a => by cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  add_left_neg := fun a => by cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  mul_assoc := fun a b c => by cases a.1 <;> cases a.2 <;> cases b.1 <;> cases b.2 <;> cases c.1 <;> cases c.2 <;> rfl
  one_mul := fun a => by cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  mul_one := fun a => by cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  left_distrib := fun a b c => by cases a.1 <;> cases a.2 <;> cases b.1 <;> cases b.2 <;> cases c.1 <;> cases c.2 <;> rfl
  right_distrib := fun a b c => by cases a.1 <;> cases a.2 <;> cases b.1 <;> cases b.2 <;> cases c.1 <;> cases c.2 <;> rfl

private theorem dualF2Ring_comm (a b : Bool × Bool) :
    dualF2Ring.mul a b = dualF2Ring.mul b a := by
  cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private theorem dualF2Ring_noetherian : IsRightNoetherian dualF2Ring := by
  intro I hI0 hIadd hImul
  let enum4 : Fin 4 → Bool × Bool
    | ⟨0, _⟩ => (false, false)
    | ⟨1, _⟩ => (false, true)
    | ⟨2, _⟩ => (true, false)
    | ⟨3, _⟩ => (true, true)
  open Classical in
  let g : Fin 4 → Bool × Bool := fun i => if I (enum4 i) then enum4 i else (false, false)
  have hgI : ∀ i, I (g i) := fun i => by
    by_cases h : I (enum4 i)
    · simp only [g, h, ↓reduceIte]
    · simp only [g, h, ↓reduceIte]; exact hI0
  refine ⟨4, g, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · let idx : Fin 4 := match x with
      | (false, false) => ⟨0, by decide⟩
      | (false, true) => ⟨1, by decide⟩
      | (true, false) => ⟨2, by decide⟩
      | (true, true) => ⟨3, by decide⟩
    have hidx : enum4 idx = x := by cases x with | mk a b => cases a <;> cases b <;> rfl
    refine ⟨stdBasis dualF2Ring idx, ?_⟩
    rw [finSum_single dualF2Ring idx]
    · simp only [stdBasis, ↓reduceIte, dualF2Ring.mul_one, g, hidx, hx]
    · intro j hj; simp only [stdBasis, hj, ↓reduceIte, ring_mul_zero]
  · rintro ⟨c, rfl⟩
    have haux : ∀ {m : Nat} (f : Fin m → Bool × Bool), (∀ i, I (f i)) → I (finSum dualF2Ring f) := by
      intro m f hf
      induction m with
      | zero => exact hI0
      | succ m ih => exact hIadd _ _ (hf ⟨0, Nat.zero_lt_succ m⟩) (ih (fun j => f j.succ) (fun j => hf j.succ))
    exact haux (fun i => dualF2Ring.mul (g i) (c i)) (fun i => hImul (g i) (c i) (hgI i))

-- ε-acyclicity of projective modules and finite projective resolutions over F_2[ε]/(ε^2)
private def IsEpsAcyclic {N : Type} (mN : RightModData (Bool × Bool) dualF2Ring N) : Prop :=
  ∀ x : N, mN.smul x (false, true) = mN.zero → ∃ y : N, mN.smul y (false, true) = x

-- Free module on a set X over dualF2Ring via finite lists of pairs (quotiented by evaluation? No: Finsupp!)
private abbrev DualFinsupp (X : Type) :=
  { f : X → Bool × Bool // ∃ L : List X, ∀ a, f a ≠ (false, false) → a ∈ L }

private def dualFinsuppMod (X : Type) : RightModData (Bool × Bool) dualF2Ring (DualFinsupp X) where
  zero := ⟨fun _ => (false, false), ⟨[], fun _ h => absurd rfl h⟩⟩
  add := fun f g => ⟨fun a => dualF2Ring.add (f.1 a) (g.1 a), by
    rcases f.2 with ⟨Lf, hLf⟩
    rcases g.2 with ⟨Lg, hLg⟩
    refine ⟨Lf ++ Lg, fun a ha => ?_⟩
    by_cases hfa : f.1 a = (false, false)
    · apply List.mem_append_right
      apply hLg a
      intro hga
      apply ha; dsimp only; rw [hfa, hga]; rfl
    · exact List.mem_append_left _ (hLf a hfa)⟩
  neg := fun f => f
  smul := fun f r => ⟨fun a => dualF2Ring.mul (f.1 a) r, by
    rcases f.2 with ⟨Lf, hLf⟩
    refine ⟨Lf, fun a ha => hLf a (fun hfa => ha (by dsimp only; rw [hfa]; exact ring_zero_mul dualF2Ring r))⟩⟩
  add_assoc := fun _ _ _ => Subtype.ext (funext (fun _ => dualF2Ring.add_assoc _ _ _))
  add_comm := fun _ _ => Subtype.ext (funext (fun _ => dualF2Ring.add_comm _ _))
  zero_add := fun _ => Subtype.ext (funext (fun _ => dualF2Ring.zero_add _))
  add_left_neg := fun _ => Subtype.ext (funext (fun _ => dualF2Ring.add_left_neg _))
  smul_add := fun _ _ _ => Subtype.ext (funext (fun _ => dualF2Ring.right_distrib _ _ _))
  add_smul := fun _ _ _ => Subtype.ext (funext (fun _ => dualF2Ring.left_distrib _ _ _))
  smul_mul := fun _ _ _ => Subtype.ext (funext (fun _ => (dualF2Ring.mul_assoc _ _ _).symm))
  smul_one := fun _ => Subtype.ext (funext (fun _ => dualF2Ring.mul_one _))

private theorem dualFinsupp_eval_invar {N : Type} (mN : RightModData (Bool × Bool) dualF2Ring N)
    (f : DualFinsupp N) {L₁ L₂ : List N}
    (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (hL₁ : ∀ a, f.1 a ≠ (false, false) → a ∈ L₁)
    (hL₂ : ∀ a, f.1 a ≠ (false, false) → a ∈ L₂) :
    modListSum mN (L₁.map (fun a => mN.smul a (f.1 a))) =
      modListSum mN (L₂.map (fun a => mN.smul a (f.1 a))) := by
  have hsub : ∀ (A B : List N), A.Nodup → B.Nodup →
      (∀ a ∈ A, f.1 a ≠ (false, false) → a ∈ B) →
      (∀ b ∈ B, f.1 b ≠ (false, false) → b ∈ A) →
      modListSum mN (A.map (fun a => mN.smul a (f.1 a))) =
        modListSum mN (B.map (fun a => mN.smul a (f.1 a))) := by
    intro A
    induction A with
    | nil =>
      intro B _ _ _ hBA
      have hz : B.map (fun a => mN.smul a (f.1 a)) = B.map (fun _ => mN.zero) := by
        apply List.map_congr_left
        intro b hb
        by_cases hfb : f.1 b = (false, false)
        · rw [hfb]; exact mod_smul_zero mN b
        · exact absurd (hBA b hb hfb) (List.not_mem_nil)
      rw [hz, modListSum_zero]; rfl
    | cons a rest ih =>
      intro B hndA hndB hAB hBA
      rcases List.nodup_cons.mp hndA with ⟨hanot, hnd_rest⟩
      by_cases hfa : f.1 a = (false, false)
      · simp only [List.map_cons, modListSum]
        rw [hfa]
        change mN.add (mN.smul a dualF2Ring.zero) _ = _
        rw [mod_smul_zero, mN.zero_add]
        apply ih B hnd_rest hndB (fun x hx => hAB x (List.Mem.tail _ hx))
        intro b hb hfb
        rcases List.mem_cons.mp (hBA b hb hfb) with rfl | hb'
        · exact absurd hfa hfb
        · exact hb'
      · have haB : a ∈ B := hAB a (List.Mem.head _) hfa
        -- Extract a from B using eraseP / filter
        open Classical in
        let B' := B.filter (fun x => decide (x ≠ a))
        have hB_split : modListSum mN (B.map (fun x => mN.smul x (f.1 x))) =
            mN.add (mN.smul a (f.1 a)) (modListSum mN (B'.map (fun x => mN.smul x (f.1 x)))) := by
          clear ih hAB hBA hndA hnd_rest hanot rest hfa
          induction B with
          | nil => exact nomatch haB
          | cons b bs ihB =>
            rcases List.nodup_cons.mp hndB with ⟨hbnot, hnd_bs⟩
            rcases List.mem_cons.mp haB with rfl | ha_bs
            · simp only [List.map_cons, modListSum, B', List.filter_cons, ne_eq, not_true_eq_false,
                decide_false, Bool.false_eq_true, ↓reduceIte]
              congr 1
              have hfilt : bs.filter (fun x => decide (x ≠ a)) = bs := by
                apply List.filter_eq_self.mpr
                intro x hx
                simp only [ne_eq, decide_eq_true_eq]
                intro hxa; subst hxa; exact hbnot hx
              rw [hfilt]
            · have hne : b ≠ a := fun h => hbnot (h ▸ ha_bs)
              simp only [List.map_cons, modListSum, B', List.filter_cons, ne_eq, hne,
                  not_false_eq_true, decide_true, ↓reduceIte]
              rw [ihB hnd_bs ha_bs, ← mN.add_assoc, mN.add_comm (mN.smul b (f.1 b)), mN.add_assoc]
        rw [hB_split]
        simp only [List.map_cons, modListSum]
        congr 1
        apply ih B' hnd_rest (hndB.filter _)
        · intro x hx hfx
          have hxa : x ≠ a := fun h => hanot (h ▸ hx)
          exact List.mem_filter.mpr ⟨hAB x (List.Mem.tail _ hx) hfx, by simp [hxa]⟩
        · intro b hb hfb
          rcases List.mem_filter.mp hb with ⟨hbB, hba⟩
          have hne : b ≠ a := by simpa using hba
          rcases List.mem_cons.mp (hBA b hbB hfb) with rfl | hb'
          · exact absurd rfl hne
          · exact hb'
  exact hsub L₁ L₂ hnd₁ hnd₂ (fun a _ ha => hL₂ a ha) (fun b _ hb => hL₁ b hb)

private theorem list_exists_nodup_equiv {α : Type} (L : List α) :
    ∃ L' : List α, L'.Nodup ∧ ∀ a, a ∈ L' ↔ a ∈ L := by
  induction L with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons a rest ih =>
    rcases ih with ⟨L', hnd, hmem⟩
    open Classical in
    by_cases ha : a ∈ L'
    · refine ⟨L', hnd, fun x => ?_⟩
      rw [hmem x, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun hxa => by rw [hxa]; exact (hmem a).mp ha) id⟩
    · refine ⟨a :: L', List.nodup_cons.mpr ⟨ha, hnd⟩, fun x => ?_⟩
      simp only [List.mem_cons, hmem x]

private theorem dualF2_proj_acyclic {N : Type} (mN : RightModData (Bool × Bool) dualF2Ring N)
    (hProj : IsProjective dualF2Ring mN) : IsEpsAcyclic mN := by
  -- Build canonical surjection eval : dualFinsuppMod N → mN
  have hnd_ex : ∀ f : DualFinsupp N, ∃ L : List N, L.Nodup ∧ ∀ a, f.1 a ≠ (false, false) → a ∈ L := by
    intro f
    rcases f.2 with ⟨L, hL⟩
    rcases list_exists_nodup_equiv L with ⟨L', hnd, hmem⟩
    exact ⟨L', hnd, fun a ha => (hmem a).mpr (hL a ha)⟩
  let evalFn : DualFinsupp N → N := fun f =>
    let L := Classical.choose (hnd_ex f)
    modListSum mN (L.map (fun a => mN.smul a (f.1 a)))
  have heval_eq : ∀ (f : DualFinsupp N) (L : List N), L.Nodup →
      (∀ a, f.1 a ≠ (false, false) → a ∈ L) →
      evalFn f = modListSum mN (L.map (fun a => mN.smul a (f.1 a))) := fun f L hnd hL =>
    dualFinsupp_eval_invar mN f (Classical.choose_spec (hnd_ex f)).1 hnd
      (Classical.choose_spec (hnd_ex f)).2 hL
  let evalHom : RightModHom (dualFinsuppMod N) mN := {
    fn := evalFn
    map_zero := by rw [heval_eq _ [] List.nodup_nil (fun _ h => absurd rfl h)]; rfl
    map_add := fun f g => by
      rcases hnd_ex f with ⟨Lf, _, hLf⟩
      rcases hnd_ex g with ⟨Lg, _, hLg⟩
      rcases list_exists_nodup_equiv (Lf ++ Lg) with ⟨L, hnd, hmem⟩
      have hLf' : ∀ a, f.1 a ≠ (false, false) → a ∈ L :=
        fun a ha => (hmem a).mpr (List.mem_append_left _ (hLf a ha))
      have hLg' : ∀ a, g.1 a ≠ (false, false) → a ∈ L :=
        fun a ha => (hmem a).mpr (List.mem_append_right _ (hLg a ha))
      have hLfg : ∀ a, ((dualFinsuppMod N).add f g).1 a ≠ (false, false) → a ∈ L := by
        intro a ha
        by_cases hfa : f.1 a = (false, false)
        · apply hLg' a; intro hga; apply ha; change dualF2Ring.add (f.1 a) (g.1 a) = _; rw [hfa, hga]; rfl
        · exact hLf' a hfa
      rw [heval_eq _ L hnd hLfg, heval_eq f L hnd hLf', heval_eq g L hnd hLg', ← modListSum_add]
      congr 1; apply List.map_congr_left; intro a _; exact mN.add_smul a (f.1 a) (g.1 a)
    map_smul := fun f r => by
      rcases hnd_ex f with ⟨L, hnd, hL⟩
      have hLr : ∀ a, ((dualFinsuppMod N).smul f r).1 a ≠ (false, false) → a ∈ L :=
        fun a ha => hL a (fun hfa => ha (by change dualF2Ring.mul (f.1 a) r = _; rw [hfa]; exact ring_zero_mul dualF2Ring r))
      rw [heval_eq _ L hnd hLr, heval_eq f L hnd hL, ← modListSum_smul]
      congr 1; apply List.map_congr_left; intro a _; exact mN.smul_mul a (f.1 a) r
  }
  have heval_surj : ∀ x : N, ∃ f : DualFinsupp N, evalHom.fn f = x := by
    intro x
    open Classical in
    let fx : DualFinsupp N := ⟨fun a => if a = x then (true, false) else (false, false),
      ⟨[x], fun a ha => by
        by_cases h : a = x
        · rw [h]; exact List.Mem.head _
        · exact absurd (by simp [h]) ha⟩⟩
    refine ⟨fx, ?_⟩
    change evalFn fx = x
    rw [heval_eq fx [x] (List.pairwise_singleton _ x) (fun a ha => by
      by_cases h : a = x
      · rw [h]; exact List.Mem.head _
      · exact absurd (by simp [fx, h]) ha)]
    simp only [List.map_cons, List.map_nil, modListSum, fx, ↓reduceIte, mod_add_zero]
    exact mN.smul_one x
  let idN : RightModHom mN mN :=
    { fn := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  rcases hProj (dualFinsuppMod N) mN evalHom heval_surj idN with ⟨s, hs⟩
  intro x hx
  have hsx : (dualFinsuppMod N).smul (s.fn x) (false, true) = (dualFinsuppMod N).zero := by
    rw [← s.map_smul, hx, s.map_zero]
  let ySup : DualFinsupp N := ⟨fun a => (((s.fn x).1 a).2, false), by
    rcases (s.fn x).2 with ⟨L, hL⟩
    refine ⟨L, fun a ha => hL a (fun h0 => ha (by dsimp only; rw [h0]))⟩⟩
  have hy_eq : (dualFinsuppMod N).smul ySup (false, true) = s.fn x := by
    apply Subtype.ext; funext a
    have h0 := congrArg (fun (f : DualFinsupp N) => f.1 a) hsx
    change dualF2Ring.mul ((s.fn x).1 a) (false, true) = (false, false) at h0
    change dualF2Ring.mul (((s.fn x).1 a).2, false) (false, true) = (s.fn x).1 a
    cases hpair : (s.fn x).1 a with
    | mk b1 b2 =>
      rw [hpair] at h0
      cases b1 <;> cases b2
      · rfl
      · rfl
      · exact absurd (congrArg Prod.snd h0) (by decide)
      · exact absurd (congrArg Prod.snd h0) (by decide)
  refine ⟨evalHom.fn ySup, ?_⟩
  rw [← evalHom.map_smul, hy_eq, hs x]

private theorem dualF2_res_acyclic :
    ∀ (d : Nat) {N : Type} (mN : RightModData (Bool × Bool) dualF2Ring N),
      HasFinProjRes dualF2Ring mN d → IsEpsAcyclic mN
  | 0, _, mN, hRes => dualF2_proj_acyclic mN hRes
  | d + 1, _, mN, hRes => by
    rcases hRes with ⟨P, mP, K, mK, ι, π, hP, hι_inj, hπ_surj, hcomp, hex, hK⟩
    have hP_ac := dualF2_proj_acyclic mP hP
    have hK_ac := dualF2_res_acyclic d mK hK
    intro x hx
    rcases hπ_surj x with ⟨p, hp⟩
    have hπpe : π.fn (mP.smul p (false, true)) = mN.zero := by
      rw [π.map_smul, hp, hx]
    rcases hex _ hπpe with ⟨k, hk⟩
    have hke : mK.smul k (false, true) = mK.zero := by
      apply hι_inj
      rw [ι.map_smul, hk, ← mP.smul_mul, ι.map_zero]
      exact mod_smul_zero mP p
    rcases hK_ac k hke with ⟨k', hk'⟩
    have hdiff : mP.smul (mP.add p (mP.neg (ι.fn k'))) (false, true) = mP.zero := by
      rw [mP.smul_add, mod_neg_smul, ← ι.map_smul, hk', hk, mod_add_right_neg]
    rcases hP_ac _ hdiff with ⟨p', hp'⟩
    refine ⟨π.fn p', ?_⟩
    rw [← π.map_smul, hp', modHom_map_sub, hp, hcomp k',
        (mod_neg_unique mN (mN.zero_add mN.zero)).symm, mod_add_zero]

private theorem part4b :
    ∃ (R : Type) (rR : RingData R),
      (∀ a b, rR.mul a b = rR.mul b a) ∧
      IsRightNoetherian rR ∧
      ∀ (n : Nat) (rT : RingData (TwistedElem rR n)),
        IsTwistedTensorRing rR (fun _ => ringHomId rR) rT →
        ∃ (M : Type) (mM : RightModData (TwistedElem rR n) rT M)
          (p : Nat) (φ : RightModHom (finFreeMod rT p) (finFreeMod rT 1))
          (π : RightModHom (finFreeMod rT 1) mM),
          (∀ z, ∃ y, π.fn y = z) ∧
          (∀ y, π.fn y = mM.zero ↔ ∃ x, φ.fn x = y) ∧
          (∀ d : Nat, ¬ HasFinProjRes rT mM d) := by
  refine ⟨Bool × Bool, dualF2Ring, dualF2Ring_comm, dualF2Ring_noetherian, ?_⟩
  intro n rT hspec
  have heq := twistedRing_unique hspec
  subst heq
  let rT := twistedRing dualF2Ring n (fun _ => ringHomId dualF2Ring)
  have hmul_nil : ∀ (a b : TwistedElem dualF2Ring n),
      (rT.mul a b).1 [] = dualF2Ring.mul (a.1 []) (b.1 []) := by
    intro a b
    change dualF2Ring.add dualF2Ring.zero (dualF2Ring.mul (a.1 []) (b.1 [])) = _
    exact dualF2Ring.zero_add _
  let mF2 : RightModData (TwistedElem dualF2Ring n) rT Bool := {
    zero := false
    add := xor
    neg := fun b => b
    smul := fun b t => b && (t.1 []).1
    add_assoc := Bool.xor_assoc
    add_comm := Bool.xor_comm
    zero_add := Bool.false_xor
    add_left_neg := Bool.xor_self
    smul_add := fun a b t => by cases a <;> cases b <;> cases (t.1 []).1 <;> rfl
    add_smul := fun a t₁ t₂ => by
      change (a && xor (t₁.1 []).1 (t₂.1 []).1) = xor (a && (t₁.1 []).1) (a && (t₂.1 []).1)
      cases a <;> cases (t₁.1 []).1 <;> cases (t₂.1 []).1 <;> rfl
    smul_mul := fun a t₁ t₂ => by
      rw [hmul_nil]
      exact (Bool.and_assoc _ _ _).symm
    smul_one := fun a => Bool.and_true a
  }
  let π : RightModHom (finFreeMod rT 1) mF2 := {
    fn := fun y => ((y ⟨0, Nat.zero_lt_succ 0⟩).1 []).1
    map_zero := rfl
    map_add := fun _ _ => rfl
    map_smul := fun y t => by
      change ((rT.mul (y ⟨0, Nat.zero_lt_succ 0⟩) t).1 []).1 = _
      rw [hmul_nil]; rfl
  }
  let epsElem : TwistedElem dualF2Ring n := twistedScalar dualF2Ring n (false, true)
  let gens : Fin (n + 1) → TwistedElem dualF2Ring n :=
    Fin.cases epsElem (fun i => twistedGen dualF2Ring i)
  let φ : RightModHom (finFreeMod rT (n + 1)) (finFreeMod rT 1) := linCombHom rT gens
  have hwt_id : ∀ (w : List (Fin n)) (r : Bool × Bool),
      wordTwist (fun _ : Fin n => ringHomId dualF2Ring) w r = r := by
    intro w r
    induction w with
    | nil => rfl
    | cons _ rest ih => exact ih
  refine ⟨Bool, mF2, n + 1, φ, π, ?_, ?_, ?_⟩
  · -- Surjectivity of π
    intro b
    cases b
    · exact ⟨(finFreeMod rT 1).zero, rfl⟩
    · exact ⟨fun _ => rT.one, rfl⟩
  · -- ker π = im φ
    intro y
    constructor
    · intro hy0
      let t := y ⟨0, Nat.zero_lt_succ 0⟩
      have ht0 : (t.1 []).1 = false := hy0
      -- Decompose t = epsElem * scalar ((t.1 []).2, false) + ∑_i e_i * tail_i(t)
      let x0 : TwistedElem dualF2Ring n := twistedScalar dualF2Ring n ((t.1 []).2, false)
      let tailT : Fin n → TwistedElem dualF2Ring n := fun i =>
        ⟨fun w => t.1 (i :: w), by
          rcases t.2 with ⟨N, hN⟩
          refine ⟨N, fun w hw => hN (i :: w) (by simp only [List.length_cons]; omega)⟩⟩
      let x : Fin (n + 1) → TwistedElem dualF2Ring n := Fin.cases x0 tailT
      refine ⟨x, funext (fun j => ?_)⟩
      have hj0 : j = ⟨0, Nat.zero_lt_succ 0⟩ := Subsingleton.elim j _
      subst hj0
      apply twistedElem_ext
      intro w
      change (finSum rT (fun i => rT.mul (gens i) (x i))).1 w = t.1 w
      have hfinSum_w : ∀ {m : Nat} (f : Fin m → TwistedElem dualF2Ring n),
          (finSum rT f).1 w = finSum dualF2Ring (fun i => (f i).1 w) := by
        intro m f
        induction m with
        | zero => rfl
        | succ m ih => simp only [finSum]; exact congrArg (dualF2Ring.add _) (ih _)
      rw [hfinSum_w]
      have h0n : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
      simp only [finSum, h0n, gens, x, Fin.cases_zero, Fin.cases_succ]
      cases w with
      | nil =>
        have heps_nil : (rT.mul epsElem x0).1 [] = t.1 [] := by
          rw [hmul_nil]
          change dualF2Ring.mul (false, true) ((t.1 []).2, false) = t.1 []
          cases hpair : t.1 [] with
          | mk b1 b2 =>
            rw [hpair] at ht0
            simp only at ht0
            subst ht0
            cases b2 <;> rfl
        have htail_nil : finSum dualF2Ring (fun i : Fin n => (rT.mul (twistedGen dualF2Ring i) (tailT i)).1 []) =
            dualF2Ring.zero := by
          rw [finSum_congr dualF2Ring (g := fun _ => dualF2Ring.zero), finSum_zero]
          intro i; rw [hmul_nil]; rfl
        rw [heps_nil, htail_nil, ring_add_zero dualF2Ring]
      | cons j0 rest =>
        have heps_cons : (rT.mul epsElem x0).1 (j0 :: rest) = dualF2Ring.zero := by
          have hsc : rT.mul epsElem x0 = twistedScalar dualF2Ring n (dualF2Ring.mul (false, true) ((t.1 []).2, false)) :=
            ((twistedScalarHom dualF2Ring n _).map_mul _ _).symm
          rw [hsc]; rfl
        have hgen_mul : ∀ i : Fin n, (rT.mul (twistedGen dualF2Ring i) (tailT i)).1 (j0 :: rest) =
            if i = j0 then t.1 (j0 :: rest) else dualF2Ring.zero := by
          intro i
          change natSum dualF2Ring ((j0 :: rest).length + 1) _ = _
          rw [natSum_single dualF2Ring ((j0 :: rest).length + 1) 1 _ (by simp)]
          · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
                twistedGen, hwt_id, tailT]
            by_cases hij : i = j0
            · subst hij; simp only [↓reduceIte, dualF2Ring.one_mul]
            · have hne : j0.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
              simp only [hij, hne, ↓reduceIte, ring_zero_mul]
          · intro k hk hk1
            cases k with
            | zero => simp only [List.take_zero, twistedGen, hwt_id, ring_zero_mul]
            | succ k' =>
              cases k' with
              | zero => exact absurd rfl hk1
              | succ k'' =>
                cases rest with
                | nil => have : (j0 :: ([] : List (Fin n))).length = 1 := rfl; omega
                | cons _ _ => simp only [List.take_succ_cons, twistedGen, hwt_id, ring_zero_mul]
        rw [heps_cons, dualF2Ring.zero_add, finSum_congr dualF2Ring hgen_mul,
            finSum_single dualF2Ring j0]
        · simp only [↓reduceIte]
        · intro i hi; simp only [hi, ↓reduceIte]
    · rintro ⟨x, rfl⟩
      change ((finSum rT (fun i => rT.mul (gens i) (x i))).1 []).1 = false
      have hall0 : ∀ i : Fin (n + 1), ((rT.mul (gens i) (x i)).1 []).1 = false := by
        intro i
        rw [hmul_nil]
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      have haux : ∀ {m : Nat} (f : Fin m → TwistedElem dualF2Ring n),
          (∀ i, ((f i).1 []).1 = false) → ((finSum rT f).1 []).1 = false := by
        intro m f hf
        induction m with
        | zero => rfl
        | succ m ih =>
          change xor (((f ⟨0, Nat.zero_lt_succ m⟩).1 []).1) (((finSum rT (fun j => f j.succ)).1 []).1) = false
          rw [hf ⟨0, Nat.zero_lt_succ m⟩, ih (fun j => f j.succ) (fun j => hf j.succ)]; rfl
      exact haux _ hall0
  · -- No finite projective resolution of any length d
    intro d hRes
    have hResR := part4a (Bool × Bool) dualF2Ring n (fun _ => ringHomId dualF2Ring)
      rT (twistedScalarHom dualF2Ring n _) (twistedRing_isSpec dualF2Ring n _) (fun _ => rfl)
      Bool mF2 d hRes
    have hAc := dualF2_res_acyclic d (restrictMod (twistedScalarHom dualF2Ring n _) mF2) hResR
    rcases hAc true rfl with ⟨y, hy⟩
    change (y && false) = true at hy
    rw [Bool.and_false] at hy
    exact Bool.noConfusion hy

end OMA.P_mo_431591

theorem OMA.solution : type_of% @OMA.S_mo_431591.main :=
  ⟨OMA.P_mo_431591.part1, OMA.P_mo_431591.part2,
   ⟨OMA.P_mo_431591.part3a, OMA.P_mo_431591.part3b⟩,
   ⟨OMA.P_mo_431591.part4a, OMA.P_mo_431591.part4b⟩⟩
