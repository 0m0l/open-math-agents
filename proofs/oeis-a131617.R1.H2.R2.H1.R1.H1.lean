import OMAReductions.R_oeis_a131617_R1_H2_R2_H1_R1

-- Step oeis-a131617.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a131617.R1.H2.R2.H1.R1
-- Credit: @AaronChapman (kernel certificate originally by @mohui666; modular helpers adapted from A131617.R1.H1 / TerryFYL / woud420)

/-!
The residue advances by one modular multiplication per exponent. A digit test
stops at the first five, so leading zeros play no role. The modular starting
value of each block is computed by repeated squaring. The strict evaluation
helper and repeated-squaring lemma are adapted from the checked A131617.R1.H1
proof, which credits TerryFYL and woud420.
-/

namespace DecimalSuffixFives

abbrev modulus : ℕ := 10 ^ 146
def forceN {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with | 0 => f 0 | k+1 => f (k+1)
theorem forceN_eq {α : Type} (v : ℕ) (f : ℕ → α) : forceN v f = f v := by cases v <;> rfl

def modular (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1%m
  | f+1,b,e =>
    if e=0 then 1%m else
      forceN ((b*b)%m) fun t => forceN (modular m f t (e/2)) fun z =>
        if e%2=1 then (z*b)%m else z

theorem modular_spec (m f b e : ℕ) (h : e<2^f) : modular m f b e = b^e%m := by
  induction f generalizing b e with
  | zero =>
    have : e=0 := by simpa using h
    subst e;simp [modular]
  | succ f ih =>
    have he : e/2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    simp only [modular,forceN_eq]
    by_cases z : e=0
    · simp [z]
    rw [if_neg z,ih _ _ he]
    have lift : ((b*b)%m)^(e/2) ≡ (b*b)^(e/2) [MOD m] :=
      (Nat.mod_modEq _ _).pow _
    by_cases parity : e%2=1
    · rw [if_pos parity]
      have ev : 2*(e/2)+1=e := by omega
      have useful : ((((b*b)%m)^(e/2))%m)*b ≡ (b*b)^(e/2)*b [MOD m] :=
        ((Nat.mod_modEq _ _).trans lift).mul_right b
      rw [show (b*b)^(e/2)*b=b^e by rw [←pow_two,←pow_mul,←pow_succ,ev]] at useful
      exact useful
    · rw [if_neg parity]
      have ev : 2*(e/2)=e := by omega
      rw [←pow_two,←pow_mul,ev] at lift
      simpa only [Nat.ModEq,pow_two] using lift

def hasFive : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    x % 10 == 5 || forceN (x / 10) (hasFive fuel)

theorem hasFive_sound (fuel x : ℕ) (h : hasFive fuel x = true) :
    5 ∈ Nat.digits 10 x := by
  induction fuel generalizing x with
  | zero => simp [hasFive] at h
  | succ fuel ih =>
    rw [hasFive, forceN_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · have h5 := beq_iff_eq.mp h
      have hx : 0 < x := by omega
      rw [Nat.digits_def' (by decide) hx]
      exact List.mem_cons.mpr (Or.inl h5.symm)
    · have htail := ih (x/10) h
      by_cases hx : x = 0
      · subst x
        simp at htail
      · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
        exact List.mem_cons_of_mem _ htail

/-- Bit i records whether the three-digit block i contains a five. -/
def mask : ℕ := 0x802008020ffc2008020080200802008020ffc2008020080200802008020ffc2008020080200802008020ffc200802008020fffffffffffffffffffffffff0802008020ffc2008020080200802008020ffc2008020080200802008020ffc2008020080200802008020ffc2008020080200802008020ffc200802008020

def hit (r : ℕ) : Bool := ((mask >>> r) % 2 == 1)

theorem hit_table : ∀ i : Fin 1000, hit i.val = true → hasFive 3 i.val = true := by
  decide +kernel

theorem liftDigit {n : ℕ} (h : 5 ∈ Nat.digits 10 (n / 10)) :
    5 ∈ Nat.digits 10 n := by
  by_cases hz : n = 0
  · simp [hz] at h
  · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz)]
    exact List.mem_cons_of_mem _ h

def inChunks : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, x => hit (x % 1000) || forceN (x / 1000) (inChunks fuel)

theorem inChunks_sound (fuel x : ℕ) (h : inChunks fuel x = true) :
    5 ∈ Nat.digits 10 x := by
  induction fuel generalizing x with
  | zero => simp [inChunks] at h
  | succ fuel ih =>
    rw [inChunks, forceN_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · have hsmall := hit_table ⟨x % 1000, Nat.mod_lt _ (by decide)⟩ h
      apply hasFive_sound 3 x
      simp only [hasFive, forceN_eq, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hsmall ⊢
      omega
    · apply liftDigit
      apply liftDigit
      apply liftDigit
      simpa only [Nat.div_div_eq_div_mul] using ih (x / 1000) h

def block : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, r =>
    inChunks 49 r && forceN ((r * 3) % modulus) (block count)

theorem block_sound (count start : ℕ) (h : block count (3^start % modulus) = true)
    (j : ℕ) (hj : j < count) : 5 ∈ Nat.digits 10 (3^(start+j) % modulus) := by
  induction count generalizing start j with
  | zero => omega
  | succ count ih =>
    rw [block, forceN_eq, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using inChunks_sound _ _ h.1
    | succ j =>
      have hstep : (3 ^ start % modulus * 3) % modulus = 3 ^ (start+1) % modulus := by
        rw [pow_succ, Nat.mod_mul_mod]
      rw [hstep] at h
      simpa only [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1 j] using
        ih (start+1) h.2 j (by omega)

def checkBlock (start count : ℕ) : Bool :=
  forceN (modular modulus 32 3 start) (block count)

theorem checkBlock_sound {start count j : ℕ} (hstart : start < 2^32)
    (h : checkBlock start count = true) (hj : j < count) :
    5 ∈ Nat.digits 10 (3^(start+j) % modulus) := by
  simp only [checkBlock,forceN_eq,modular_spec _ _ _ _ hstart] at h
  exact block_sound count start h j hj


def tile : ℕ → ℕ → Bool
  | 0, _ => true
  | groups + 1, start =>
    checkBlock start 1000 && tile groups (start+1000)

theorem tile_sound (groups start : ℕ) (hstart : start + 1000 * groups < 2^32)
    (h : tile groups start = true) (j : ℕ) (hj : j < 1000 * groups) :
    5 ∈ Nat.digits 10 (3^(start+j) % modulus) := by
  induction groups generalizing start j with
  | zero => simp at hj
  | succ groups ih =>
    rw [Nat.mul_succ] at hj hstart
    rw [tile, Bool.and_eq_true] at h
    by_cases hsmall : j < 1000
    · exact checkBlock_sound (by omega) h.1 hsmall
    · have := ih (start+1000) (by omega) h.2 (j-1000) (by omega)
      rwa [show start+1000+(j-1000) = start+j by omega] at this

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 200000 in
theorem b0 : ∀ b < 4, tile 25 (1000000001 + 100000 * 0 + 25000 * b) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 200000 in
theorem b1 : ∀ b < 4, tile 25 (1000000001 + 100000 * 1 + 25000 * b) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 200000 in
theorem b2 : ∀ b < 4, tile 25 (1000000001 + 100000 * 2 + 25000 * b) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 200000 in
theorem b3 : ∀ b < 4, tile 25 (1000000001 + 100000 * 3 + 25000 * b) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 200000 in
theorem b4 : ∀ b < 4, tile 25 (1000000001 + 100000 * 4 + 25000 * b) = true := by decide +kernel

theorem all_blocks (c : ℕ) (hc : c < 20) : tile 25 (1000000001 + 25000 * c) = true := by
  have h : ∀ K < 5, ∀ b < 4, tile 25 (1000000001 + 100000 * K + 25000 * b) = true := by
    intro K hK; interval_cases K
    exacts [b0, b1, b2, b3, b4]
  have := h (c / 4) (by omega) (c % 4) (by omega)
  rwa [show 1000000001 + 100000 * (c / 4) + 25000 * (c % 4) = 1000000001 + 25000 * c by omega] at this

end DecimalSuffixFives

open DecimalSuffixFives
theorem OMA.solution : OMA.R_oeis_a131617_R1_H2_R2_H1_R1.H1 := by
  intro k hlo hhi
  change 1000000000 < k at hlo
  change k ≤ 1000500000 at hhi
  have h := tile_sound 25 _ (by norm_num; omega) (all_blocks ((k-1000000001)/25000) (by omega))
    ((k-1000000001) % 25000) (by omega)
  rwa [show 1000000001 + 25000 * ((k-1000000001)/25000) + (k-1000000001) % 25000 = k by omega] at h
