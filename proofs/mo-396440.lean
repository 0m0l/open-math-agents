import OMAStatements.S_mo_396440
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod

open OMA.S_mo_396440

namespace OMA.P_mo_396440

lemma laurentQ_split (ω : LaurentQ) (k : Int) :
    ω k = residueFormQ (ω (-1)) k + derivLaurentQ (antiderivLaurentQ ω) k := by
  by_cases hk : k = -1
  · subst k
    simp [residueFormQ, derivLaurentQ]
  · have hn : k + 1 ≠ 0 := by omega
    have hq : ((k + 1 : Int) : Rat) ≠ 0 := by exact_mod_cast hn
    simp only [residueFormQ, derivLaurentQ, antiderivLaurentQ, if_neg hk, if_neg hn,
      zero_add, add_sub_cancel_right]
    rw [mul_left_comm, mul_inv_cancel₀ hq, mul_one]

lemma seriesP_zero {p : Nat} (hp : p ≥ 2) (f : SeriesP p) (n : Nat)
    (h : p ∣ n + 1) : (derivP p hp f n).val = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)

lemma cartier_index {p : Nat} (hp : p ≥ 2) (m : Nat) :
    p ∣ p * m + (p - 1) + 1 := by
  refine ⟨m + 1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma cartier_zero {p : Nat} (hp : p ≥ 2) (f : SeriesP p) :
    cartierOp p (derivP p hp f) = zeroSeriesP p hp := by
  funext m
  exact Fin.ext (seriesP_zero hp f _ (cartier_index hp m))

lemma inv_cartier_index {p : Nat} (hp : p ≥ 2) (n : Nat) :
    n % p = p - 1 ↔ p ∣ n + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod n 1, Nat.mod_eq_of_lt (show 1 < p by omega)]
  have hlt := Nat.mod_lt n (show 0 < p by omega)
  by_cases h : n % p + 1 = p
  · exact iff_of_true (by omega) (by rw [h, Nat.mod_self])
  · rw [Nat.mod_eq_of_lt (show n % p + 1 < p by omega)]
    omega

lemma fin_eq_of_cast {p : Nat} [NeZero p] {x y : Fin p}
    (h : (x.val : ZMod p) = (y.val : ZMod p)) : x = y := by
  apply Fin.ext
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
    using congrArg ZMod.val h

lemma kernelP (p : Nat) (hp : IsPrimeNat p) (f : SeriesP p) :
    derivP p hp.1 f = zeroSeriesP p hp.1 ↔ ∀ k : Nat, ¬ p ∣ k → (f k).val = 0 := by
  letI : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
  constructor
  · intro h k hk
    cases k with
    | zero => exact (hk (dvd_zero p)).elim
    | succ n =>
      have hz := congrArg (fun g : SeriesP p => ((g n).val : ZMod p)) h
      change (((n + 1) * (f (n + 1)).val % p : Nat) : ZMod p) =
        ((0 : Nat) : ZMod p) at hz
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_zero] at hz
      have hnd : ((n + 1 : Nat) : ZMod p) ≠ 0 :=
        fun hn => hk ((ZMod.natCast_eq_zero_iff _ _).mp hn)
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hz).resolve_left hnd)
      exact Nat.eq_zero_of_dvd_of_lt hd (f (n + 1)).isLt
  · intro h
    funext n
    apply Fin.ext
    by_cases hn : p ∣ n + 1
    · exact seriesP_zero hp.1 f n hn
    · change (n + 1) * (f (n + 1)).val % p = 0
      rw [h _ hn, Nat.mul_zero, Nat.zero_mod]

lemma splitP (p : Nat) (hp : IsPrimeNat p) (ω : SeriesP p) :
    ∃ F : SeriesP p,
      ω = addSeriesP hp.1 (invCartier p hp.1 (cartierOp p ω)) (derivP p hp.1 F) := by
  letI : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  let F : SeriesP p
    | 0 => ⟨0, by have := hp.1; omega⟩
    | n + 1 => ⟨(((n + 1 : Nat) : ZMod p)⁻¹ * (ω n).val).val, ZMod.val_lt _⟩
  use F
  funext n
  apply fin_eq_of_cast
  change ((ω n).val : ZMod p) =
    (((invCartier p hp.1 (cartierOp p ω) n).val + (derivP p hp.1 F n).val) % p : Nat)
  rw [ZMod.natCast_mod, Nat.cast_add]
  by_cases hn : p ∣ n + 1
  · have hm := (inv_cartier_index hp.1 n).mpr hn
    have hidx : p * (n / p) + (p - 1) = n := by have := Nat.mod_add_div n p; omega
    simp [invCartier, hm, cartierOp, hidx, seriesP_zero hp.1 F n hn]
  · have hm := fun h => hn ((inv_cartier_index hp.1 n).mp h)
    have hz : ((n + 1 : Nat) : ZMod p) ≠ 0 :=
      fun h => hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
    simp only [invCartier, if_neg hm, Nat.cast_zero, zero_add]
    change ((ω n).val : ZMod p) = (((n + 1) * (F (n + 1)).val % p : Nat) : ZMod p)
    rw [ZMod.natCast_mod, Nat.cast_mul]
    change _ = _ * (((((n + 1 : Nat) : ZMod p)⁻¹ * (ω n).val).val : Nat) : ZMod p)
    rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

lemma laurentP_zero {p : Nat} (hp : p ≥ 2) (f : LaurentP p) (k : Int)
    (h : (p : Int) ∣ k + 1) : (derivLaurentP p hp f k).val = 0 := by
  change (((k + 1) * ((f (k + 1)).val : Int)) % (p : Int)).toNat = 0
  rw [Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)]
  rfl

end OMA.P_mo_396440

open OMA.P_mo_396440

theorem OMA.solution : type_of% @OMA.S_mo_396440.main := by
  refine ⟨⟨?_, ?_, ?_, laurentQ_split, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨fun _ => cartier_zero, ?_, kernelP, splitP, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro f
    constructor
    · intro h n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hz : ((k + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      exact (mul_eq_zero.mp (h k)).resolve_left hz
    · intro h n
      simp [derivQ, h (n + 1) (by omega)]
  · intro ω
    funext n
    have hn : ((n + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    change ((n + 1 : Nat) : Rat) * (ω n * (((n + 1 : Nat) : Rat)⁻¹)) = ω n
    rw [mul_left_comm, mul_inv_cancel₀ hn, mul_one]
  · intro f
    simp [derivLaurentQ]
  · intro ω
    constructor
    · rintro ⟨f, rfl⟩
      simp [derivLaurentQ]
    · intro h
      exact ⟨antiderivLaurentQ ω, funext fun k => by simpa [h, residueFormQ] using (laurentQ_split ω k).symm⟩
  · intro p hp m
    funext n
    apply Fin.ext
    by_cases hn : n + 1 = p * m
    · exact seriesP_zero hp _ _ ⟨m, hn⟩
    · simp [derivP, monoSeriesP, zeroSeriesP, hn]
  · exact fun p hp f m => seriesP_zero hp f _ (cartier_index hp m)
  · rintro p hp ω ⟨m, hm⟩ ⟨f, rfl⟩
    exact hm (seriesP_zero hp f _ (cartier_index hp m))
  · rintro p hp m ⟨f, hf⟩
    have h := congrArg (fun g : SeriesP p => (g (p * m + (p - 1))).val) hf
    simpa [monoSeriesP, seriesP_zero hp f _ (cartier_index hp m)] using h
  · intro p hp g
    funext m
    simp [cartierOp, invCartier, Nat.mul_add_mod, Nat.mod_eq_of_lt (show p - 1 < p by omega),
      Nat.mul_add_div (show 0 < p by omega), Nat.div_eq_of_lt (show p - 1 < p by omega)]
  · intro p hp ω
    constructor
    · rintro ⟨F, rfl⟩
      exact cartier_zero hp.1 F
    · intro h
      obtain ⟨F, hF⟩ := splitP p hp ω
      have hi : invCartier p hp.1 (zeroSeriesP p hp.1) = zeroSeriesP p hp.1 := by
        funext n
        unfold invCartier
        split <;> rfl
      rw [h, hi] at hF
      refine ⟨F, (funext fun n => Fin.ext ?_).trans hF.symm⟩
      simp [addSeriesP, zeroSeriesP, Nat.mod_eq_of_lt (derivP p hp.1 F n).isLt]
  · intro p hp f m
    exact laurentP_zero hp f _ ⟨m, sub_add_cancel _ _⟩
  · rintro p hp m ⟨f, hf⟩
    have hz := laurentP_zero hp f (Int.ofNat p * m - 1) ⟨m, sub_add_cancel _ _⟩
    rw [hf] at hz
    simpa [laurentMonoP] using hz
  · intro p hp
    let r : Int := -(p : Int)
    have hr : r < 0 := by dsimp [r]; omega
    refine ⟨laurentMonoP p hp r, ⟨r.natAbs, ?_⟩, ?_, ?_⟩
    · intro k hk
      have hn : k ≠ r := by rintro rfl; omega
      simp [laurentMonoP, hn]
    · intro k
      by_cases hk : k + 1 = r
      · exact laurentP_zero hp _ _ ⟨-1, by rw [hk]; simp [r]⟩
      · simp [derivLaurentP, laurentMonoP, hk]
    · rintro ⟨g, hg⟩
      have h := congrArg (fun f : LaurentP p => (f r).val) hg
      simpa [toPunctured, hr, laurentMonoP] using h
