import OMAReductions.R_Erdos687_erdos_687_variants_iwaniec_R2
import Mathlib

/-!
The quantitative short-interval sieve input is Theorem 1.2 of
`A quadratic bound for Jacobsthal's function` (OpenAI, September 2026,
openai/math commit adc7f1241b42e322a6451854ab7e4b4c146bf78a).
A separate Euler-product growth estimate supplies the density surplus.
Translations of the forbidden residues let us sum over disjoint full
blocks, and the natural log2 threshold follows by comparing with Real.log.
This formalizes the transfer proposed on the desk in note #888063.
-/

namespace OMA.R_Erdos687_erdos_687_variants_iwaniec_R2_H1_R1

open Filter Asymptotics
open scoped BigOperators

private theorem shift_modEq (a : ℕ → ℕ) (offset : ℕ) {p : ℕ} (hp : 0 < p) :
    offset + (a p % p + (p - offset % p)) ≡ a p [MOD p] := by
  have hmod := Nat.mod_lt offset hp
  calc
    offset + (a p % p + (p - offset % p)) ≡ offset % p + (a p % p + (p - offset % p)) [MOD p] :=
      (Nat.mod_modEq offset p).symm.add_right _
    _ = p + a p % p := by omega
    _ ≡ a p [MOD p] := Nat.add_modEq_left.trans (Nat.mod_modEq _ _)

/-- Separate full blocks can use different translations of the forbidden
residues. Their sifted points inject disjointly into the full interval. -/
theorem sum_full_blocks_le (primes : Finset ℕ) (hpr : ∀ p ∈ primes, 0 < p)
    (a : ℕ → ℕ) (n length : ℕ) :
    let sift (b : ℕ → ℕ) (N : ℕ) :=
      (Finset.Icc 1 N).filter fun t => ∀ p ∈ primes, t % p ≠ b p % p
    let shift (offset p : ℕ) := a p % p + (p - offset % p)
    (∑ j ∈ Finset.range (n / length), (sift (shift (j * length)) length).card) ≤
      (sift a n).card := by
  intro sift shift
  let e (j : ℕ) : ℕ ↪ ℕ :=
    ⟨fun t => j * length + t, fun _ _ h => Nat.add_left_cancel h⟩
  let block (j : ℕ) :=
    (sift (shift (j * length)) length).map (e j)
  have bounds {j t : ℕ} (h : t ∈ block j) :
      j * length < t ∧ t ≤ (j + 1) * length := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
    change j * length < j * length + u ∧
      j * length + u ≤ (j + 1) * length
    rw [Nat.add_mul, one_mul]
    omega
  have separated (j k : ℕ) (hjk : j < k) : Disjoint (block j) (block k) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    have h := Nat.mul_le_mul_right length hjk
    exact (not_lt_of_ge ((bounds ht).2.trans h)) (bounds hu).1
  have hdis : (↑(Finset.range (n / length)) : Set ℕ).PairwiseDisjoint block := by
    intro j _ k _ hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact separated j k h
    · exact (separated k j h).symm
  have incl : (Finset.range (n / length)).biUnion block ⊆ sift a n := by
    intro t ht
    obtain ⟨j, hj, hb⟩ := Finset.mem_biUnion.mp ht
    have hj' := Finset.mem_range.mp hj
    have ⟨htlo, hthi⟩ := bounds hb
    have hdiv : (j + 1) * length ≤ n :=
      (Nat.mul_le_mul_right length hj').trans (Nat.div_mul_le_self n length)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hb
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, hthi.trans hdiv⟩, ?_⟩
    intro p hp hres
    have hshort := (Finset.mem_filter.mp hu).2 p hp
    apply hshort
    apply Nat.ModEq.add_left_cancel' (j * length)
    exact (show j * length + u ≡ a p [MOD p] from hres).trans
      (shift_modEq a (j * length) (hpr p hp)).symm
  have hc := Finset.card_le_card incl
  rw [Finset.card_biUnion hdis] at hc
  simpa [block] using hc

/-- A lower density holding uniformly in a short block also holds on the
covered portion of any longer interval. The discarded tail has length < length. -/
theorem density_transfer {primes : Finset ℕ} (hpr : ∀ p ∈ primes, 0 < p)
    (a : ℕ → ℕ) (n : ℕ) {length : ℕ} (hl : 0 < length)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let sift (b : ℕ → ℕ) (N : ℕ) :=
      (Finset.Icc 1 N).filter fun t => ∀ p ∈ primes, t % p ≠ b p % p
    (∀ b : ℕ → ℕ, ρ * (length : ℝ) ≤ (sift b length).card) →
      ρ * ((n : ℝ) - length) ≤ (sift a n).card := by
  intro sift hshort
  let shift (offset p : ℕ) := a p % p + (p - offset % p)
  have tail : n < n / length * length + length := by
    have hm := Nat.mod_lt n hl
    have hd := Nat.mod_add_div n length
    rw [mul_comm length (n / length)] at hd
    omega
  have hcover : (n : ℝ) - length ≤ (n / length : ℕ) * (length : ℝ) := by
    have ht : (n : ℝ) ≤ (n / length : ℕ) * (length : ℝ) + length := by
      exact_mod_cast tail.le
    linarith
  calc
    _ ≤ ρ * ((n / length : ℕ) * (length : ℝ)) := mul_le_mul_of_nonneg_left hcover hρ
    _ = ∑ _j ∈ Finset.range (n / length), ρ * (length : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ ∑ j ∈ Finset.range (n / length),
        ((sift (shift (j * length)) length).card : ℝ) :=
      Finset.sum_le_sum fun j _ => hshort (shift (j * length))
    _ ≤ _ := by exact_mod_cast sum_full_blocks_le primes hpr a n length

private theorem log_le_log2_succ {x : ℕ} (hx : 1 < x) :
    Real.log (x : ℝ) ≤ ((x.log2 + 1 : ℕ) : ℝ) := by
  have hpow : (x : ℝ) < (2 : ℝ) ^ (x.log2 + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := x))
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlog := Real.log_lt_log hx0 hpow
  rw [Real.log_pow] at hlog
  have htwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  exact hlog.le.trans (by
    simpa using mul_le_mul_of_nonneg_left htwo
      (Nat.cast_nonneg (α := ℝ) (x.log2 + 1)))

private theorem nat_ratio_le_log_ratio {x : ℕ} (hx : 1 < x) :
    ((x / (x.log2 + 1) : ℕ) : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) := by
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  apply (le_div_iff₀ (Real.log_pos hxR)).mpr
  refine (mul_le_mul_of_nonneg_left (log_le_log2_succ hx) (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast Nat.div_mul_le_self x (x.log2 + 1)

/-- A real-log lower density in any block of at most half the target length
implies the natural-log2 threshold in the exact desk statement. -/
theorem erdos687_threshold
    (hshort : ∀ᶠ x : ℕ in atTop,
      let small := (x / 2).primesLE
      ∃ length : ℕ, 0 < length ∧ 2 * length ≤ x^2 ∧
        ∀ b : ℕ → ℕ, (2002 / Real.log (x : ℝ)^2) * (length : ℝ) ≤
          ((Finset.Icc 1 length).filter fun t => ∀ p ∈ small, t % p ≠ b p % p).card) :
    ∀ᶠ x : ℕ in atTop, ∀ a : ℕ → ℕ,
      let small := (x / 2).primesLE
      1000 * (x / (x.log2 + 1))^2 <
        ((Finset.Icc 1 (x^2)).filter fun t => ∀ p ∈ small, t % p ≠ a p % p).card := by
  filter_upwards [hshort, eventually_ge_atTop (2 : ℕ)] with x hshort hx a
  obtain ⟨length, hl, hcap, hs⟩ := hshort
  have hx' : 1 < x := by omega
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx'
  have hlog := Real.log_pos hxR
  have hcapR : 2 * (length : ℝ) ≤ (x : ℝ)^2 := by exact_mod_cast hcap
  have hhalf : (x : ℝ)^2 / 2 ≤ ((x^2 : ℕ) : ℝ) - length := by
    push_cast
    linarith
  let ρ : ℝ := 2002 / Real.log (x : ℝ)^2
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hcount := density_transfer (primes := (x / 2).primesLE)
    (fun p hp => (Nat.mem_primesLE.mp hp).2.pos) a (x^2) hl hρ hs
  have hnum : 0 < (x : ℝ) / Real.log (x : ℝ) :=
    div_pos (by linarith) hlog
  have hsquare : (((x / (x.log2 + 1) : ℕ) : ℝ))^2 ≤
      ((x : ℝ) / Real.log (x : ℝ))^2 := by
    gcongr
    exact nat_ratio_le_log_ratio hx'
  let small := (x / 2).primesLE
  have hlt : (1000 : ℝ) * (((x / (x.log2 + 1) : ℕ) : ℝ))^2 <
      ((Finset.Icc 1 (x^2)).filter fun t => ∀ p ∈ small, t % p ≠ a p % p).card := by
    calc
      _ ≤ 1000 * ((x : ℝ) / Real.log (x : ℝ))^2 := by gcongr
      _ < 1001 * ((x : ℝ) / Real.log (x : ℝ))^2 := by
        apply mul_lt_mul_of_pos_right (by norm_num)
        positivity
      _ = ρ * ((x : ℝ)^2 / 2) := by rw [div_pow]; dsimp [ρ]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hhalf hρ).trans hcount
  exact_mod_cast hlt


/-- The quantitative survivor bound from Theorem 1.2 of
`A quadratic bound for Jacobsthal's function`, restricted to natural cutoffs. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℕ in atTop, ∀ a : ℕ → ℕ,
    let L := Real.log (z : ℝ)
    let w := L / (Real.log L)^2
    let Y := ⌊(z : ℝ)^2 / L^2⌋₊
    let V := ∏ p ∈ (⌊w⌋₊ : ℕ).primesLE, (1 - (p : ℝ)⁻¹)
    c * (((Y : ℝ) * V) / (L / Real.log w)^2) ≤
      ((Finset.Icc 1 Y).filter fun t => ∀ p ∈ z.primesLE, t % p ≠ a p % p).card

/-- The Euler product, multiplied by the square of the logarithm, tends to
infinity. This weaker consequence of Mertens' estimate supplies the density. -/
def H2 : Prop :=
  Tendsto (fun w : ℝ =>
    (Real.log w)^2 * (∏ p ∈ (⌊w⌋₊ : ℕ).primesLE, (1 - (p : ℝ)⁻¹))) atTop atTop

theorem cutoff_diverges :
    Tendsto (fun z : ℕ => Real.log (z : ℝ) / (Real.log (Real.log (z : ℝ)))^2) atTop atTop := by
  have hlog : Tendsto (fun z : ℕ => Real.log (z : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ L : ℝ in atTop, (Real.log L)^2 ≤ Real.sqrt L := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1/2)
      (by norm_num)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with L hL hpos
    have hr : 0 ≤ L ^ ((1/2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log L)),
      abs_of_nonneg hr, one_mul, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg L)]
      using hL
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [hlog.eventually hsmall, hlog.eventually (eventually_gt_atTop (1 : ℝ)),
    (Real.tendsto_sqrt_atTop.comp hlog).eventually (eventually_ge_atTop M)] with z hs hp hM
  refine hM.trans ?_
  apply (le_div_iff₀ (sq_pos_of_pos (Real.log_pos hp))).mpr
  exact (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by linarith : 0 ≤ Real.log (z : ℝ)))

private theorem div_two_diverges : Tendsto (fun x : ℕ => x / 2) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (2 * n)] with x hx
  omega

private theorem block_pos_and_cap (x : ℕ) (hlog : 1 ≤ Real.log ((x / 2 : ℕ) : ℝ)) :
    let Y := ⌊((x / 2 : ℕ) : ℝ)^2 / (Real.log ((x / 2 : ℕ) : ℝ))^2⌋₊
    0 < Y ∧ 2 * Y ≤ x^2 := by
  let z := x / 2
  let L := Real.log (z : ℝ)
  let Y := ⌊(z : ℝ)^2 / L^2⌋₊
  have hL : 1 ≤ L := hlog
  have hLpos : 0 < L := by linarith
  have hLz : L ≤ (z : ℝ) := Real.log_le_self (by positivity)
  have h1 : 1 ≤ (z : ℝ)^2 / L^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hLpos), one_mul]
    exact pow_le_pow_left₀ hLpos.le hLz 2
  have hnat : 2 * z ≤ x := by dsimp [z]; omega
  have hreal : 2 * (z : ℝ) ≤ (x : ℝ) := by exact_mod_cast hnat
  have bound : (Y : ℝ) ≤ (z : ℝ)^2 :=
    (Nat.floor_le (by positivity)).trans (div_le_self (sq_nonneg _) (by nlinarith))
  have hY : 2 * (Y : ℝ) ≤ (x : ℝ)^2 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (z : ℝ)) hreal 2
    nlinarith only [bound, hpow, sq_nonneg (z : ℝ)]
  have hYnat : 2 * Y ≤ x^2 := by exact_mod_cast hY
  exact ⟨Nat.floor_pos.mpr h1, hYnat⟩

theorem short_threshold (hs : H1) (hm : H2) :
    ∀ᶠ x : ℕ in atTop,
      let small := (x / 2).primesLE
      ∃ length : ℕ, 0 < length ∧ 2 * length ≤ x^2 ∧
        ∀ b : ℕ → ℕ, (2002 / Real.log (x : ℝ)^2) * (length : ℝ) ≤
          ((Finset.Icc 1 length).filter fun t => ∀ p ∈ small, t % p ≠ b p % p).card := by
  obtain ⟨c, hc, hs⟩ := hs
  have hdiv := div_two_diverges
  have hlog : Tendsto (fun z : ℕ => Real.log (z : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcut : Tendsto (fun x : ℕ =>
      Real.log ((x / 2 : ℕ) : ℝ) / (Real.log (Real.log ((x / 2 : ℕ) : ℝ)))^2) atTop atTop :=
    cutoff_diverges.comp hdiv
  filter_upwards [hdiv.eventually hs, (hlog.comp hdiv).eventually (eventually_ge_atTop 1),
    hcut.eventually (eventually_ge_atTop 2),
    (hm.comp hcut).eventually (eventually_ge_atTop (2002 / c)),
    hdiv.eventually (eventually_ge_atTop 2)] with x hs hL hw hsize hz
  let z := x / 2
  let L := Real.log (z : ℝ)
  let w := L / (Real.log L)^2
  let Y := ⌊(z : ℝ)^2 / L^2⌋₊
  let V : ℝ := ∏ p ∈ (⌊w⌋₊ : ℕ).primesLE, (1 - (p : ℝ)⁻¹)
  change 1 ≤ L at hL
  change 2 ≤ w at hw
  change 2002 / c ≤ (Real.log w)^2 * V at hsize
  change 2 ≤ z at hz
  have hZ : (1 : ℝ) < z := by exact_mod_cast (by omega : 1 < z)
  have hX : (z : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.div_le_self x 2
  have hLpos : 0 < L := by linarith
  have hLX : L ≤ Real.log (x : ℝ) := Real.log_le_log (by linarith) hX
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith)
  have hbig : 2002 ≤ c * ((Real.log w)^2 * V) :=
    ((div_le_iff₀ hc).mp hsize).trans_eq (by ring)
  have hYZ := block_pos_and_cap x hL
  refine ⟨Y, hYZ.1, hYZ.2, fun a => ?_⟩
  have hcount : c * ((Y : ℝ) * V / (L / Real.log w)^2) ≤
      ((Finset.Icc 1 Y).filter fun t => ∀ p ∈ z.primesLE, t % p ≠ a p % p).card := hs a
  calc
    _ ≤ (2002 / L^2) * (Y : ℝ) := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
        (sq_pos_of_pos hLpos) (pow_le_pow_left₀ hLpos.le hLX 2)) (Nat.cast_nonneg _)
    _ ≤ ((c * ((Real.log w)^2 * V)) / L^2) * (Y : ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbig (sq_nonneg _))
        (Nat.cast_nonneg _)
    _ = c * ((Y : ℝ) * V / (L / Real.log w)^2) := by
      field_simp [hLpos.ne', hwlog.ne']
    _ ≤ _ := hcount

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_iwaniec_R2.H1 := by
  intro hSieve hEuler
  exact erdos687_threshold (short_threshold hSieve hEuler)

end OMA.R_Erdos687_erdos_687_variants_iwaniec_R2_H1_R1
