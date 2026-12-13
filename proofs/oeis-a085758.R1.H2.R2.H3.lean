import OMAReductions.R_oeis_a085758_R1_H2_R2
import Mathlib.NumberTheory.LucasPrimality

/-!
# A finite certificate for forced prime squares in Carmichael's totient problem

The table for coefficient 12 has 72 rows. The table for coefficient 18 has 63 rows.
A valid row adjoins a prime of the form a times a product of earlier primes plus one.
A Lucas witness verifies the candidate prime using the full prime support of its predecessor.
The prime 7 starts both tables.
-/

namespace TotientForced

private def residueAux (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n =>
    let t := residueAux p a k (n / 2)
    (if n % 2 = 1 then t * t * a else t * t) % p

private theorem residueAux_spec (p a k n : ℕ) (hn : n < 2 ^ k) :
    (residueAux p a k n : ZMod p) = (a : ZMod p) ^ n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, residueAux]
  | succ k ih =>
    have half : n / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [pow_succ] using hn)
    have rest := Nat.mod_add_div n 2
    have modulus := Nat.mod_lt n (by decide : 0 < 2)
    by_cases odd : n % 2 = 1
    · simp only [residueAux, if_pos odd, ZMod.natCast_mod, Nat.cast_mul, ih (n/2) half]
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    · simp only [residueAux, if_neg odd, ZMod.natCast_mod, Nat.cast_mul, ih (n/2) half]
      rw [← pow_add]
      congr 1
      omega

private def powerResidue (p a n : ℕ) := residueAux p a (n.log2+1) n

private theorem cast_powerResidue (p a n : ℕ) :
    (powerResidue p a n : ZMod p) = (a : ZMod p) ^ n := by
  apply residueAux_spec
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) _

abbrev Row := Bool × ℕ × List ℕ

private def test (p g : ℕ) (T : Finset ℕ) : Prop :=
  powerResidue p g (p - 1) = 1 ∧
  ∀ q ∈ insert 2 (insert 3 T), powerResidue p g ((p - 1) / q) % p ≠ 1 % p

private instance (p g : ℕ) (T : Finset ℕ) : Decidable (test p g T) := by
  unfold test
  infer_instance

private def step (c : ℕ) (known : Finset ℕ) (r : Row) : Finset ℕ :=
  let T := r.2.2.toFinset
  let z := if r.1 then c else 6
  let p := z * (∏ q ∈ T, q) + 1
  if T ⊆ known ∧ test p r.2.1 T then insert p known else known

private theorem tested_prime {z p g : ℕ} {T : Finset ℕ} (hz : z = 6 ∨ z = 12 ∨ z = 18)
    (hval : p = z * (∏ q ∈ T, q) + 1) (hT : ∀ q ∈ T, q.Prime)
    (h : test p g T) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · rw [← cast_powerResidue, h.1, Nat.cast_one]
  · intro q hq hdiv heq
    have hh : q ∣ z * (∏ r ∈ T, r) := by simpa [hval] using hdiv
    have hmem : q ∈ insert 2 (insert 3 T) := by
      rcases hq.dvd_mul.mp hh with hsmall | hprod
      · have d : q = 2 ∨ q = 3 := by
          have hd : q ∣ 36 := hsmall.trans (by rcases hz with rfl | rfl | rfl <;> decide)
          have aux : q ∣ (2 * 3)^2 := hd
          rcases hq.dvd_mul.mp (hq.dvd_of_dvd_pow aux) with h2 | h3
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
          · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
        rcases d with rfl | rfl <;> simp
      · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hprod
        have := (Nat.prime_dvd_prime_iff_eq hq (hT r hr)).mp hqr
        subst r
        simp [hr]
    rw [← cast_powerResidue, ← Nat.cast_one (R := ZMod p)] at heq
    exact h.2 q hmem ((ZMod.natCast_eq_natCast_iff ..).mp heq)

private theorem step_subset {c : ℕ} (hc : c = 12 ∨ c = 18) {S : Finset ℕ}
    (hs : ∀ q ∈ S, q.Prime) (closed : ∀ T : Finset ℕ, T ⊆ S → ∀ p : ℕ, p.Prime →
      (p = 6 * (∏ q ∈ T, q) + 1 ∨ p = c * (∏ q ∈ T, q) + 1) → p ∈ S)
    {known : Finset ℕ} (hk : known ⊆ S) (r : Row) : step c known r ⊆ S := by
  let T := r.2.2.toFinset
  let z := if r.1 then c else 6
  let p := z * (∏ q ∈ T, q) + 1
  change (if T ⊆ known ∧ test p r.2.1 T then insert p known else known) ⊆ S
  split
  next h =>
    have hTS := h.1.trans hk
    have hz : z = 6 ∨ z = c := by cases hflag : r.1 <;> simp [z,hflag]
    have hprime := tested_prime (z := z) (hz.elim Or.inl (fun eq => eq ▸ Or.inr hc))
      (show p = z * (∏ q ∈ T, q) + 1 from rfl) (fun q hq => hs q (hTS hq)) h.2
    exact Finset.insert_subset (closed T hTS p hprime (by rcases hz with h | h <;> simp [p,h])) hk
  next => exact hk

private theorem check_all {c : ℕ} (hc : c = 12 ∨ c = 18) {S : Finset ℕ}
    (hs : ∀ q ∈ S, q.Prime) (closed : ∀ T : Finset ℕ, T ⊆ S → ∀ p : ℕ, p.Prime →
      (p = 6 * (∏ q ∈ T, q) + 1 ∨ p = c * (∏ q ∈ T, q) + 1) → p ∈ S)
    (rows : List Row) (known : Finset ℕ) (hk : known ⊆ S) :
    rows.foldl (step c) known ⊆ S := by
  induction rows generalizing known with
  | nil => exact hk
  | cons r rs ih => exact ih _ (step_subset hc hs closed hk r)

private def rows12 : List Row := [
  (true, 2, []),
  (false, 3, [7]),
  (true, 5, [13]),
  (false, 3, [13]),
  (true, 2, [13, 43]),
  (true, 2, [7, 43]),
  (true, 5, [7, 13]),
  (false, 2, [7, 13]),
  (true, 5, [7, 13, 43]),
  (true, 2, [3613, 46957]),
  (true, 2, [547, 3613]),
  (false, 2, [547, 6709]),
  (true, 2, [157, 3613]),
  (true, 2, [7, 46957]),
  (false, 2, [79, 1093]),
  (true, 5, [7, 3613]),
  (true, 5, [43, 547]),
  (true, 7, [13, 1093]),
  (true, 2, [7, 1093]),
  (true, 5, [13, 547]),
  (true, 6, [43, 157]),
  (false, 2, [79, 157]),
  (true, 2, [7, 547]),
  (false, 7, [13, 547]),
  (false, 2, [43, 157]),
  (true, 2, [7, 79]),
  (false, 3, [13, 79]),
  (false, 6, [7, 79]),
  (true, 2, [43, 6709, 46957]),
  (true, 2, [13, 1093, 46957]),
  (true, 6, [7, 3613, 6709]),
  (true, 2, [7, 157, 46957]),
  (true, 6, [13, 79, 46957]),
  (false, 6, [13, 1093, 6709]),
  (true, 2, [79, 157, 3613]),
  (false, 3, [79, 157, 6709]),
  (false, 2, [7, 157, 46957]),
  (false, 3, [7, 79, 46957]),
  (false, 3, [7, 547, 6709]),
  (true, 2, [7, 157, 6709]),
  (false, 3, [43, 79, 3613]),
  (true, 2, [43, 79, 1093]),
  (false, 26, [7, 157, 6709]),
  (false, 7, [79, 157, 547]),
  (false, 10, [7, 547, 1093]),
  (true, 10, [43, 79, 547]),
  (false, 3, [43, 79, 1093]),
  (true, 7, [13, 79, 1093]),
  (false, 3, [13, 157, 1093]),
  (false, 5, [13, 43, 3613]),
  (false, 2, [7, 157, 1093]),
  (true, 5, [13, 43, 547]),
  (true, 11, [13, 79, 157]),
  (false, 3, [13, 43, 547]),
  (true, 6, [7, 13, 1093]),
  (true, 6, [7, 79, 157]),
  (false, 2, [7, 13, 1093]),
  (true, 2, [13, 43, 79]),
  (true, 6, [7, 13, 79]),
  (false, 2, [7, 1093, 3613, 46957]),
  (true, 5, [13, 157, 6709, 46957]),
  (false, 3, [43, 547, 3613, 6709]),
  (false, 11, [13, 1093, 3613, 6709]),
  (false, 3, [13, 547, 3613, 6709]),
  (false, 2, [43, 79, 547, 46957]),
  (true, 2, [13, 43, 1093, 46957]),
  (true, 2, [7, 13, 6709, 46957]),
  (true, 2, [7, 79, 1093, 46957]),
  (true, 5, [7, 547, 1093, 6709]),
  (true, 2, [13, 79, 547, 46957]),
  (false, 3, [13, 79, 1093, 46957]),
  (true, 6, [13, 79, 3613, 6709])
]

private def rows18 : List Row := [
  (true, 2, []),
  (true, 3, [7]),
  (false, 3, [7]),
  (true, 19, [127]),
  (true, 2, [43, 127]),
  (false, 3, [19, 127]),
  (true, 3, [7, 43]),
  (false, 3, [19, 43]),
  (true, 5, [7, 43, 127]),
  (true, 3, [7, 19, 127]),
  (false, 2, [7, 19, 127]),
  (false, 2, [2287]),
  (false, 6, [98299, 688087]),
  (false, 5, [98299, 304039]),
  (false, 3, [14479, 101347]),
  (true, 3, [127, 101347]),
  (true, 2, [43, 101347]),
  (false, 3, [19, 304039]),
  (true, 2, [127, 4903]),
  (false, 3, [127, 14479]),
  (true, 2, [19, 14479]),
  (false, 3, [127, 4903]),
  (false, 3, [43, 14479]),
  (true, 3, [19, 4903]),
  (false, 3, [19, 5419]),
  (true, 5, [2287, 5419, 14479]),
  (true, 6, [2287, 4903, 14479]),
  (true, 3, [43, 4903, 304039]),
  (true, 3, [127, 4903, 98299]),
  (true, 3, [7, 5419, 688087]),
  (false, 3, [7, 14479, 688087]),
  (false, 5, [43, 2287, 688087]),
  (false, 5, [7, 14479, 304039]),
  (false, 5, [19, 2287, 688087]),
  (true, 3, [127, 5419, 14479]),
  (false, 2, [43, 5419, 98299]),
  (true, 3, [7, 4903, 101347]),
  (false, 2, [19, 5419, 101347]),
  (false, 3, [19, 4903, 14479]),
  (true, 13, [7, 127, 304039]),
  (true, 3, [19, 127, 98299]),
  (false, 5, [7, 2287, 14479]),
  (true, 3, [19, 127, 14479]),
  (false, 3, [7, 127, 101347]),
  (true, 5, [43, 127, 5419]),
  (false, 3, [7, 127, 98299]),
  (true, 6, [7, 127, 14479]),
  (true, 3, [7, 127, 5419]),
  (false, 3, [19, 127, 5419]),
  (true, 5, [7, 43, 14479]),
  (false, 2, [7, 19, 98299]),
  (true, 3, [19, 43, 2287]),
  (false, 3, [19, 43, 5419]),
  (false, 17, [7, 127, 4903]),
  (false, 3, [7, 127, 2287]),
  (true, 3, [7, 19, 4903]),
  (false, 3, [7, 19, 14479]),
  (false, 5, [7, 19, 5419]),
  (false, 3, [7, 43, 2287]),
  (false, 3, [7, 43, 14479, 304039]),
  (false, 6, [19, 127, 5419, 98299]),
  (false, 3, [7, 2287, 4903, 14479]),
  (true, 3, [7, 19, 14479, 101347])
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : OMA.R_oeis_a085758_R1_H2_R2.H3 := by
  intro c hc S hs seed closed
  have start : ({7} : Finset ℕ) ⊆ S := by simpa using seed
  rcases hc with rfl | rfl
  · have h := check_all (Or.inl rfl : 12 = 12 ∨ 12 = 18) (fun q hq => (hs q hq).1) closed rows12 {7} start
    have cert : (∏ q ∈ rows12.foldl (step 12) {7}, q) = 16711499084467769043451568965528355375116008397531459057518715254732010318892171856599616469184037717941431252235506793178699642540637022100142529142168907855773032432177238324494374335059132889033763080876021076708635086194236838609413593236344477954709280755751601942274060045824895950659421096653161024671873797232147332238252024385580744361815376912395845203193467426189323369061685371697124789321856117279607576221993718062241294474705474330559008105016132926350541616057014127188939105405794769557154762101678692341 := by decide +kernel
    simpa [cert] using (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) h)
  · have h := check_all (Or.inr rfl : 18 = 12 ∨ 18 = 18) (fun q hq => (hs q hq).1) closed rows18 {7} start
    have cert : (∏ q ∈ rows18.foldl (step 18) {7}, q) = 43770353591405275089831296428412118812374682831117478768289629868452063805333880329263291188571742521999253081802926794047972690877306937631109813778452739230922362766058830658638195804628083695490243724276086985219257425543710050694061623345821766008085946800110198410704191171076824491645766803579375043418005656362751120999124849999930405504855712806810232993503438969895851191960758166154439639623955291305871703907510842983458385338070388679900202949859763059304085011817053245955846179185564100379462484212810109697 := by decide +kernel
    simpa [cert] using (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) h)

end TotientForced

namespace TotientForced

end TotientForced

theorem OMA.solution : OMA.R_oeis_a085758_R1_H2_R2.H3 := TotientForced.checked
