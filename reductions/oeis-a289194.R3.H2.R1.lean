import OMAReductions.R_oeis_a289194_R3

/-!
Odd compatible paths of even length are preserved by multiplication by any
odd integer. A spaced binary multiplier divisible by the desired factor
makes each product in a two-edge path a concatenation of separated copies.

It therefore suffices to connect each odd prime to its residue modulo four
by an even path. Factorization then gives the same property for every odd
integer. The last multiplication of residues uses the path 9, 3, 1.
-/

namespace OMA.R_oeis_a289194_R3_H2_R1

open OMA.S_oeis_a289194

private theorem good_or {a b : ℕ} (ha : NoIsolatedOne a) (hb : NoIsolatedOne b) :
    NoIsolatedOne (a ||| b) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with h | h
  · rcases ha _ h with n | ⟨pos, n⟩
    · exact Or.inl (by simp [Nat.testBit_or, n])
    · exact Or.inr ⟨pos, by simp [Nat.testBit_or, n]⟩
  · rcases hb _ h with n | ⟨pos, n⟩
    · exact Or.inl (by simp [Nat.testBit_or, n])
    · exact Or.inr ⟨pos, by simp [Nat.testBit_or, n]⟩

private theorem good_shift {a : ℕ} (k : ℕ) (ha : NoIsolatedOne a) :
    NoIsolatedOne (2 ^ k * a) := by
  intro i hi
  rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases ha _ hi.2 with n | ⟨pos,n⟩
  · left
    rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by rwa [show i + 1 - k = i - k + 1 by omega]⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by rwa [show i - 1 - k = i - k - 1 by omega]⟩

private theorem good_concat {a b k : ℕ} (ha : NoIsolatedOne a) (hb : NoIsolatedOne b)
    (below : b < 2 ^ k) : NoIsolatedOne (2 ^ k * a + b) := by
  rw [Nat.two_pow_add_eq_or_of_lt below]
  exact good_or (good_shift k ha) hb

private def spaced (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 ^ k * spaced k i + 1

private theorem good_spaced {a k : ℕ} (ha : NoIsolatedOne a) (lt : a < 2 ^ k) (t : ℕ) :
    NoIsolatedOne (a * spaced k t) := by
  induction t with
  | zero => simp [spaced, NoIsolatedOne]
  | succ t ih =>
    rw [spaced, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    exact good_concat ih ha lt

private theorem spaced_mod {m k : ℕ} (h : 2 ^ k ≡ 1 [MOD m]) (t : ℕ) :
    spaced k t ≡ t [MOD m] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [spaced]
    simpa only [one_mul] using (h.mul ih).add_right 1

private theorem odd_spaced {k : ℕ} (pos : 0 < k) (t : ℕ) :
    Odd (spaced k (t+1)) := by
  rw [spaced]
  have two : 2 ∣ (2 : ℕ) ^ k := dvd_pow_self 2 (Nat.ne_of_gt pos)
  obtain ⟨s,hs⟩ := two
  exact ⟨s * spaced k t, by rw [hs]; ac_rfl⟩

private theorem common_scaler {m a b : ℕ} (odd : Odd m)
    (ha : NoIsolatedOne a) (hb : NoIsolatedOne b) :
    ∃ R : ℕ, Odd R ∧ m ∣ R ∧ NoIsolatedOne (a * R) ∧ NoIsolatedOne (b * R) := by
  let k := (max a b + 1) * m.totient
  have pos := Nat.totient_pos.mpr odd.pos
  have hk : max a b + 1 ≤ k := Nat.le_mul_of_pos_right _ pos
  have mod : 2 ^ k ≡ 1 [MOD m] := by
    have e : (2 : ℕ) ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient odd.coprime_two_left
    simpa only [k, pow_mul', one_pow] using e.pow (max a b + 1)
  have haK : a < 2 ^ k := by
    have : a < k := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (Nat.lt_succ_self _) hk)
    exact this.trans Nat.lt_two_pow_self
  have hbK : b < 2 ^ k := by
    have : b < k := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le (Nat.lt_succ_self _) hk)
    exact this.trans Nat.lt_two_pow_self
  have hR : Odd (spaced k m) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero odd.pos.ne'
    exact odd_spaced (by omega) t
  refine ⟨spaced k m,hR,?_,good_spaced ha haK m,good_spaced hb hbK m⟩
  have h := spaced_mod mod m
  rw [Nat.ModEq, Nat.mod_self] at h
  exact Nat.dvd_of_mod_eq_zero h

private def Edge (u v : ℕ) : Prop := Odd u ∧ Odd v ∧ NoIsolatedOne (u*v)

private def ViaTwo (u v : ℕ) : Prop := ∃ w, Edge u w ∧ Edge w v

private theorem edge_symm {u v : ℕ} (e : Edge u v) : Edge v u :=
  ⟨e.2.1, e.1, by simpa only [Nat.mul_comm] using e.2.2⟩

private theorem via_scale {u v t : ℕ} (odd : Odd t) (h : ViaTwo u v) :
    ViaTwo (t*u) (t*v) := by
  obtain ⟨w, hu, hv⟩ := h
  obtain ⟨R, oddR, ⟨s, hs⟩, ga, gb⟩ := common_scaler odd hu.2.2 hv.2.2
  have oddS : Odd s := (Nat.odd_mul.mp (hs ▸ oddR)).2
  refine ⟨w*s, ⟨odd.mul hu.1, hu.2.1.mul oddS, ?_⟩,
    ⟨hv.1.mul oddS, odd.mul hv.2.1, ?_⟩⟩
  · rw [hs] at ga
    simpa only [mul_assoc, mul_comm, mul_left_comm] using ga
  · rw [hs] at gb
    simpa only [mul_assoc, mul_comm, mul_left_comm] using gb

private def EvenPath := Relation.ReflTransGen ViaTwo
private def Path := Relation.ReflTransGen Edge

private theorem even_scale {u v t : ℕ} (odd : Odd t) (h : EvenPath u v) :
    EvenPath (t*u) (t*v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.tail (via_scale odd h)

private theorem path_symm {u v : ℕ} (h : Path u v) : Path v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.head (edge_symm step)

private theorem path_of_even {u v : ℕ} (h : EvenPath u v) : Path u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    obtain ⟨w, a, b⟩ := step
    exact (ih.tail a).tail b

private theorem good_repunit {k : ℕ} (hk : 2 ≤ k) : NoIsolatedOne (2^k-1) := by
  intro i hi
  simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi ⊢
  by_cases h : i+1 < k
  · exact Or.inl h
  · exact Or.inr ⟨by omega, by omega⟩

private theorem good_bitwise {m : ℕ}
    (h : m &&& ((m <<< 1) ||| (m >>> 1)) = m) : NoIsolatedOne m := by
  intro i hi
  have check := congrArg (fun w : ℕ => w.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_or, hi, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at check
  rw [Nat.add_comm] at check
  exact check.symm

private theorem good_three : NoIsolatedOne 3 := by
  simpa only [show (2 : ℕ)^2-1=3 by decide] using good_repunit (by decide : 2≤2)

private theorem good_twentyseven : NoIsolatedOne 27 := good_bitwise (by decide +kernel)

private theorem nine_even_one : EvenPath 9 1 := by
  refine Relation.ReflTransGen.single ⟨3,⟨by decide,by decide,?_⟩,⟨by decide,by decide,?_⟩⟩
  · exact good_twentyseven
  · exact good_three


private theorem odd_remainder {u : ℕ} (h : Odd u) : u % 4 = 1 ∨ u % 4 = 3 := by
  have two := Nat.odd_iff.mp h
  omega

private theorem residue_connected
    (primes : ∀ p : ℕ, p.Prime → Odd p → EvenPath p (p % 4)) :
    ∀ n : ℕ, Odd n → EvenPath n (n % 4) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro odd
    by_cases one : n = 1
    · subst n
      exact Relation.ReflTransGen.refl
    by_cases prime : n.Prime
    · exact primes _ prime odd
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime one
    obtain ⟨q, hq⟩ := Nat.minFac_dvd n
    change n = p * q at hq
    have opq := Nat.odd_mul.mp (hq ▸ odd)
    have hlt : q < n := by
      rw [hq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt opq.2.pos
    have hqpath := ih q hlt opq.2
    have hppath := primes p hp opq.1
    have ores : Odd (p%4) := by rcases odd_remainder opq.1 with h | h <;> rw [h] <;> decide
    have first : EvenPath (p*q) ((p%4)*q) := by
      simpa only [Nat.mul_comm] using even_scale opq.2 hppath
    have last : EvenPath (p*q) ((p%4)*(q%4)) :=
      first.trans (even_scale ores hqpath)
    rw [hq, Nat.mul_mod p q 4]
    rcases odd_remainder opq.1 with ep | ep <;>
      rcases odd_remainder opq.2 with eq | eq <;> rw [ep,eq] at last ⊢
    · exact last
    · exact last
    · exact last
    · exact last.trans nine_even_one

private theorem one_from_primes
    (primes : ∀ p : ℕ, p.Prime → Odd p → EvenPath p (p % 4))
    {n : ℕ} (odd : Odd n) : Path n 1 := by
  have h := residue_connected primes n odd
  rcases odd_remainder odd with ep | ep
  · rw [ep] at h
    exact path_of_even h
  · rw [ep] at h
    exact (path_of_even h).tail ⟨by decide,by decide,good_three⟩

private theorem all_from_primes
    (primes : ∀ p : ℕ, p.Prime → Odd p → EvenPath p (p % 4))
    (u v : ℕ) (ou : Odd u) (ov : Odd v) : Path u v :=
  (one_from_primes primes ou).trans (path_symm (one_from_primes primes ov))


/-- Prime generators in the residue class 1 modulo four. -/
def H1 : Prop :=
  let edge := fun x y : ℕ => Odd x ∧ Odd y ∧ NoIsolatedOne (x * y)
  let viaTwo := fun x y : ℕ => ∃ w, edge x w ∧ edge w y
  ∀ p : ℕ, p.Prime → p % 4 = 1 → Relation.ReflTransGen viaTwo p 1

/-- Prime generators in the residue class 3 modulo four. -/
def H2 : Prop :=
  let edge := fun x y : ℕ => Odd x ∧ Odd y ∧ NoIsolatedOne (x * y)
  let viaTwo := fun x y : ℕ => ∃ w, edge x w ∧ edge w y
  ∀ p : ℕ, p.Prime → p % 4 = 3 → Relation.ReflTransGen viaTwo p 3

theorem main : H1 → H2 → OMA.R_oeis_a289194_R3.H2 := by
  intro one three
  apply all_from_primes
  intro p hp op
  rcases odd_remainder op with h | h
  · rw [h]
    exact one p hp h
  · rw [h]
    exact three p hp h

end OMA.R_oeis_a289194_R3_H2_R1
