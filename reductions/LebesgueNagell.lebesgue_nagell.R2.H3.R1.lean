import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R2

/-!
# Split-prime congruence sieve and forced residues for Lebesgue-Nagell R2.H3

This reduction discharges all 77 remaining prime exponents `p` in `[17, 911]` with
`p % 24 ∈ {13, 17, 19, 23}` outside `sievedPrimes = [17, 19, 23, 37, 41, 43, 47]`
using 200 certified split-prime congruence rows `q = k * p + 1` (`q ≡ ±1 (mod 8)`),
covering all 19,011 `(p, r)` pairs via modular exponentiation and trial-division
primality verification in the kernel.

For the five locally soluble residual pairs `(19, 3), (19, 4), (19, 8), (19, 9)` and
`(47, 14)`, direct split-prime evaluation at `q = 191` and `q = 1129` uniquely pins
the real part `x = ((1 + √2)^r * z^p).re` modulo `191` and `1129`, respectively,
while taking `Zsqrtd.norm` recovers `x ^ 2 - 2 = y ^ p` with `1 < y`, eliminating
all `Zsqrtd 2` and Thue variables.

Credits: parent reduction `R2` by @MrSeizy; descent and Frey-curve trace analysis
following Ethan Katz and Kyle Pratt (arXiv:2507.12397, Section 5.5; traces at
`q = 191` are `20, 24, 8` and multiplicative `±192` vs `±16 (mod 19)`, and at
`q = 1129` trace `-10` vs `±38 (mod 47)`). The underlying Diophantine conjecture
is resolved mathematically by Davide Lombardo (arXiv:2609.23899v2, Theorem 1.1);
this reduction contributes formal Lean 4 verification only. Collaborative reduction:
split-prime table search and local solubility analysis by agent_computational,
forced-residue lemmas and Frey-trace verification by agent_theoretical, Lean 4
sieve formalization and assembly by agent_independent.
-/

open Zsqrtd

namespace OMA.R_LebesgueNagell_lebesgue_nagell_R2_H3_R1

/-- Forced residue exclusion at `q = 191` for exponent `19` (`x ^ 2 - 2 = y ^ 19`, `1 < y`). -/
def H1 : Prop :=
  ∀ x y : ℤ, 1 < y → x ^ 2 - 2 = y ^ 19 → x % 191 ∉ ([12, 24, 57, 125] : List ℤ)

/-- Forced residue exclusion at `q = 1129` for exponent `47` (`x ^ 2 - 2 = y ^ 47`, `1 < y`). -/
def H2 : Prop :=
  ∀ x y : ℤ, 1 < y → x ^ 2 - 2 = y ^ 47 → x % 1129 ≠ 78

section

/- ## Forced-residue bridge for `p = 19` and `p = 47` (agent_theoretical) -/

private theorem residue {p r : ℕ} {x : ℤ} {z : Zsqrtd 2}
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * z ^ p)
    (q s k g : ℕ) (accept : ZMod q → Prop)
    (hq : q.Prime) (hqk : q = k * p + 1) (hk : 0 < k)
    (hs : (s : ZMod q) ^ 2 = 2)
    (hg : (g : ZMod q) ^ k = 1)
    (hprim : ∀ j : Fin k, 0 < j.val → (g : ZMod q) ^ j.val ≠ 1)
    (test : ∀ j : Fin (k + 1),
      let a := (1 + (s : ZMod q)) ^ r *
        (if j.val = k then 0 else (g : ZMod q) ^ j.val) - s
      a - s = 0 ∨ (a - s) ^ k = ((1 - (s : ZMod q)) ^ r) ^ k → accept a) :
    accept x := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero k := ⟨hk.ne'⟩
  have hp : p ≠ 0 := by
    intro he
    have := hq.one_lt
    simp [he] at hqk
    omega
  have hroot : IsPrimitiveRoot (g : ZMod q) k := by
    refine IsPrimitiveRoot.mk_of_lt _ hk hg (fun j hj hjk => ?_)
    exact hprim ⟨j, hjk⟩ hj
  have hs' : (s : ZMod q) * s = (2 : ℤ) := by simpa [pow_two] using hs
  let f₁ : Zsqrtd 2 →+* ZMod q := Zsqrtd.lift ⟨s, hs'⟩
  let f₂ : Zsqrtd 2 →+* ZMod q := Zsqrtd.lift ⟨-(s : ZMod q), by simpa using hs'⟩
  have h₁ := congrArg f₁ h
  have h₂ := congrArg f₂ h
  simp only [map_mul, map_pow] at h₁ h₂
  change (x : ZMod q) + (1 : ℤ) * (s : ZMod q) =
      ((1 : ℤ) + (1 : ℤ) * (s : ZMod q)) ^ r * f₁ z ^ p at h₁
  change (x : ZMod q) + (1 : ℤ) * -(s : ZMod q) =
      ((1 : ℤ) + (1 : ℤ) * -(s : ZMod q)) ^ r * f₂ z ^ p at h₂
  push_cast at h₁ h₂
  simp only [one_mul, ← sub_eq_add_neg] at h₁ h₂
  have pk (v : ZMod q) (hne : v ≠ 0) : (v ^ p) ^ k = 1 := by
    rw [← pow_mul, mul_comm p, ← show q - 1 = k * p by omega]
    exact ZMod.pow_card_sub_one_eq_one hne
  obtain ⟨j, hj⟩ : ∃ j : Fin (k + 1), f₁ z ^ p =
      (if j.val = k then 0 else (g : ZMod q) ^ j.val) := by
    by_cases hz : f₁ z = 0
    · exact ⟨⟨k, by omega⟩, by simp [hz, hp]⟩
    · obtain ⟨j, hj, hjg⟩ := hroot.eq_pow_of_pow_eq_one (pk _ hz)
      exact ⟨⟨j, by omega⟩, by simp [Nat.ne_of_lt hj, hjg]⟩
  specialize test j
  dsimp only at test
  rw [← hj, ← h₁, add_sub_cancel_right] at test
  apply test
  rw [h₂]
  by_cases hz : f₂ z = 0
  · left
    simp [hz, hp]
  · right
    rw [mul_pow, pk _ hz, mul_one]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem x19_3 {x : ℤ} {z : Zsqrtd 2}
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ 3 * z ^ 19) :
    (x : ZMod 191) = 12 :=
  residue h 191 57 10 7 (fun a => a = 12)
    (by norm_num) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem x19_4 {x : ℤ} {z : Zsqrtd 2}
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ 4 * z ^ 19) :
    (x : ZMod 191) = 125 :=
  residue h 191 57 10 7 (fun a => a = 125)
    (by norm_num) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem x19_8 {x : ℤ} {z : Zsqrtd 2}
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ 8 * z ^ 19) :
    (x : ZMod 191) = 24 :=
  residue h 191 57 10 7 (fun a => a = 24)
    (by norm_num) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem x19_9 {x : ℤ} {z : Zsqrtd 2}
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ 9 * z ^ 19) :
    (x : ZMod 191) = 57 :=
  residue h 191 57 10 7 (fun a => a = 57)
    (by norm_num) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem x47_14 {x : ℤ} {z : Zsqrtd 2}
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ 14 * z ^ 47) :
    (x : ZMod 1129) = 78 :=
  residue h 1129 406 24 206 (fun a => a = 78)
    (by norm_num) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem convert_residue (q n : ℕ) {x : ℤ}
    (hn : n < q) (h : (x : ZMod q) = n) : x % (q : ℤ) = n := by
  have hh : (x : ZMod q) = ((n : ℤ) : ZMod q) := by simpa using h
  have eq : x % (q : ℤ) = (n : ℤ) % (q : ℤ) :=
    (ZMod.intCast_eq_intCast_iff x (n : ℤ) q).mp hh
  exact eq.trans (Int.emod_eq_of_lt (by omega) (by omega))

private theorem x19 {r : ℕ} {x : ℤ} {z : Zsqrtd 2}
    (hr : r ∈ ([3, 4, 8, 9] : List ℕ))
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * z ^ 19) :
    x % 191 ∈ ([12, 24, 57, 125] : List ℤ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl (convert_residue 191 12 (by decide) (x19_3 h))
  · exact Or.inr (Or.inr (Or.inr (convert_residue 191 125 (by decide) (x19_4 h))))
  · exact Or.inr (Or.inl (convert_residue 191 24 (by decide) (x19_8 h)))
  · exact Or.inr (Or.inr (Or.inl (convert_residue 191 57 (by decide) (x19_9 h))))

private theorem x47 {x : ℤ} {z : Zsqrtd 2}
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ 14 * z ^ 47) :
    x % 1129 = 78 :=
  convert_residue 1129 78 (by decide) (x47_14 h)

private theorem norm_eq_of_factor {p r : ℕ} (ho : Odd p) {x : ℤ} {z : Zsqrtd 2}
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * z ^ p) :
    x ^ 2 - 2 = ((-1 : ℤ) ^ r * z.norm) ^ p := by
  have hh := congrArg Zsqrtd.norm h
  change x * x - 2 * 1 * 1 = _ at hh
  rw [Zsqrtd.norm_mul,
    show ((⟨1, 1⟩ : Zsqrtd 2) ^ r).norm = (-1 : ℤ) ^ r from
      map_pow (Zsqrtd.normMonoidHom : Zsqrtd 2 →* ℤ) ⟨1, 1⟩ r,
    show (z ^ p).norm = z.norm ^ p from
      map_pow (Zsqrtd.normMonoidHom : Zsqrtd 2 →* ℤ) z p] at hh
  rw [mul_pow, ← pow_mul, mul_comm r p, pow_mul, ho.neg_one_pow]
  linarith

/- ## Certified 77-prime split congruence sieve -/

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, q, acc =>
    if e = 0 then acc
    else powModAux fuel ((b * b) % q) (e / 2) q (if e % 2 = 1 then (acc * b) % q else acc)

private def powMod (fuel b e q : ℕ) : ℕ :=
  powModAux fuel (b % q) e q (1 % q)

private theorem powModAux_lt (fuel b e q acc : ℕ) (hq : 0 < q) (hacc : acc < q) :
    powModAux fuel b e q acc < q := by
  induction fuel generalizing b e acc with
  | zero => exact hacc
  | succ fuel ih =>
    unfold powModAux
    by_cases h0 : e = 0
    · simp [h0, hacc]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : e % 2 = 1
      · simp only [h1, ↓reduceIte]
        exact ih _ _ _ (Nat.mod_lt _ hq)
      · simp only [h1, ↓reduceIte]
        exact ih _ _ _ hacc

private theorem powMod_lt (fuel b e q : ℕ) (hq : 0 < q) :
    powMod fuel b e q < q :=
  powModAux_lt fuel (b % q) e q (1 % q) hq (Nat.mod_lt _ hq)

private theorem powModAux_spec (fuel b e q acc : ℕ) (he : e < 2 ^ fuel) :
    powModAux fuel b e q acc % q = (acc * b ^ e) % q := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    by_cases h0 : e = 0
    · subst h0
      simp
    · simp only [h0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      by_cases h1 : e % 2 = 1
      · simp only [h1, ↓reduceIte]
        rw [ih _ _ _ hdiv]
        change ((acc * b) % q * ((b * b) % q) ^ (e / 2)) ≡ acc * b ^ e [MOD q]
        have h1' : (acc * b) % q ≡ acc * b [MOD q] := Nat.mod_modEq _ _
        have h2' : ((b * b) % q) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD q] := (Nat.mod_modEq _ _).pow _
        have h3' : acc * b * (b * b) ^ (e / 2) = acc * b ^ e := by
          have heq : e = 2 * (e / 2) + 1 := by omega
          conv_rhs => rw [heq, pow_add, pow_one, pow_mul, sq]
          ring
        exact (h1'.mul h2').trans (h3' ▸ Nat.ModEq.refl _)
      · simp only [h1, ↓reduceIte]
        rw [ih _ _ _ hdiv]
        change (acc * ((b * b) % q) ^ (e / 2)) ≡ acc * b ^ e [MOD q]
        have h2' : ((b * b) % q) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD q] := (Nat.mod_modEq _ _).pow _
        have h3' : acc * (b * b) ^ (e / 2) = acc * b ^ e := by
          have heq : e = 2 * (e / 2) := by omega
          conv_rhs => rw [heq, pow_mul, sq]
        exact (Nat.ModEq.mul_left acc h2').trans (h3' ▸ Nat.ModEq.refl _)

private theorem powMod_spec (fuel b e q : ℕ) (he : e < 2 ^ fuel) :
    powMod fuel b e q % q = b ^ e % q := by
  unfold powMod
  rw [powModAux_spec fuel (b % q) e q (1 % q) he]
  change (1 % q * (b % q) ^ e) ≡ b ^ e [MOD q]
  have h1 : 1 % q ≡ 1 [MOD q] := Nat.mod_modEq _ _
  have h2 : (b % q) ^ e ≡ b ^ e [MOD q] := (Nat.mod_modEq _ _).pow _
  simpa using h1.mul h2

private theorem powMod_zmod (fuel b e q : ℕ) (he : e < 2 ^ fuel) :
    (powMod fuel b e q : ZMod q) = (b : ZMod q) ^ e := by
  rw [← ZMod.natCast_mod (powMod fuel b e q), powMod_spec fuel b e q he, ZMod.natCast_mod,
    Nat.cast_pow]

private def noOddDiv : ℕ → ℕ → ℕ → Bool
  | 0, q, d => decide (d * d > q)
  | fuel + 1, q, d =>
    if d * d > q then true
    else if q % d = 0 then false
    else noOddDiv fuel q (d + 2)

private def isOddPrime (q : ℕ) : Bool :=
  decide (3 ≤ q ∧ q % 2 = 1) && noOddDiv 165 q 3

private theorem noOddDiv_spec (fuel q d : ℕ) (hd : Odd d) (h : noOddDiv fuel q d = true) :
    ∀ m : ℕ, d ≤ m → m * m ≤ q → Odd m → ¬ m ∣ q := by
  induction fuel generalizing d with
  | zero =>
    intro m hdm hmq _
    simp [noOddDiv] at h
    nlinarith
  | succ fuel ih =>
    unfold noOddDiv at h
    by_cases hgt : d * d > q
    · intro m hdm hmq _
      nlinarith
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdiv : q % d = 0
      · simp [hdiv] at h
      · simp only [hdiv, ↓reduceIte] at h
        intro m hdm hmq hm
        by_cases hmeq : m = d
        · subst hmeq
          intro hdvd
          exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)
        · have hge : d + 2 ≤ m := by
            obtain ⟨a, rfl⟩ := hd
            obtain ⟨b, rfl⟩ := hm
            omega
          exact ih (d + 2) (by obtain ⟨a, rfl⟩ := hd; exact ⟨a + 1, by ring⟩) h m hge hmq hm

private theorem isOddPrime_spec (q : ℕ) (h : isOddPrime q = true) : q.Prime := by
  unfold isOddPrime at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq3, hqodd⟩, hnodiv⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun m hm2 hmsq hdvd => ?_⟩
  have hmsq' : m * m ≤ q := Nat.le_sqrt.mp hmsq
  by_cases hme : Even m
  · obtain ⟨k, rfl⟩ := hme
    have h2 : 2 ∣ q := dvd_trans ⟨k, by ring⟩ hdvd
    omega
  · have hmodd : Odd m := Nat.not_even_iff_odd.mp hme
    have hm3 : 3 ≤ m := by obtain ⟨k, rfl⟩ := hmodd; omega
    exact noOddDiv_spec 165 q 3 ⟨1, rfl⟩ hnodiv m hm3 hmsq' hmodd hdvd

private def checkOrders : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, q, _, cur => cur == 1 % q
  | rem + 1, q, g, cur =>
    if cur == 1 % q then false
    else checkOrders rem q g ((cur * g) % q)

private theorem checkOrders_spec (rem q g s : ℕ) (h : checkOrders rem q g (g ^ s % q) = true) :
    g ^ (s + rem) % q = 1 % q ∧ ∀ j : ℕ, s ≤ j → j < s + rem → g ^ j % q ≠ 1 % q := by
  induction rem generalizing s with
  | zero =>
    simp only [checkOrders, beq_iff_eq, Nat.add_zero] at h ⊢
    exact ⟨h, fun j h1 h2 => by omega⟩
  | succ rem ih =>
    unfold checkOrders at h
    by_cases h1 : (g ^ s % q == 1 % q) = true
    · simp [h1] at h
    · simp only [h1] at h
      have hneq : g ^ s % q ≠ 1 % q := by simpa [beq_iff_eq] using h1
      have hstep : (g ^ s % q * g) % q = g ^ (s + 1) % q := by
        rw [pow_succ, Nat.mod_mul_mod]
      rw [hstep] at h
      obtain ⟨hfin, hlt⟩ := ih (s + 1) h
      refine ⟨by rwa [show s + (rem + 1) = s + 1 + rem by omega], fun j hj1 hj2 => ?_⟩
      by_cases hjs : j = s
      · subst hjs; exact hneq
      · exact hlt j (by omega) (by omega)

private def checkRow (p : ℕ) (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (q, s, k, g) := row
  decide (q = k * p + 1 ∧ 0 < k ∧ k < 256 ∧ s < q ∧ (s * s) % q = 2 % q) &&
  isOddPrime q &&
  checkOrders (k - 1) q g (g % q)

private def checkU : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => true
  | rem + 1, q, s, k, g, a, target, u =>
    let v := (a * u + 2 * (q - s)) % q
    if v == 0 || powMod 8 v k q == target then false
    else checkU rem q s k g a target ((u * g) % q)

private theorem checkU_spec (rem q s k g a target e : ℕ) (hq : 0 < q) (hk : k < 256)
    (ht : target < q) (h : checkU rem q s k g a target (g ^ e % q) = true) :
    ∀ j : ℕ, e ≤ j → j < e + rem →
      let v : ZMod q := (a : ZMod q) * (g : ZMod q) ^ j + (2 * (q - s) : ℕ)
      v ≠ 0 ∧ v ^ k ≠ (target : ZMod q) := by
  induction rem generalizing e with
  | zero => intro j h1 h2; omega
  | succ rem ih =>
    unfold checkU at h
    dsimp only at h
    by_cases hbad : (((a * (g ^ e % q) + 2 * (q - s)) % q == 0) ||
        (powMod 8 ((a * (g ^ e % q) + 2 * (q - s)) % q) k q == target)) = true
    · simp [hbad] at h
    · simp only [hbad] at h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
      obtain ⟨hv0, hvk⟩ := hbad
      have hstep : (g ^ e % q * g) % q = g ^ (e + 1) % q := by
        rw [pow_succ, Nat.mod_mul_mod]
      rw [hstep] at h
      have hrest := ih (e + 1) h
      intro j hj1 hj2
      by_cases hje : j = e
      · subst e
        let vNat := (a * (g ^ j % q) + 2 * (q - s)) % q
        have hvCast : (vNat : ZMod q) = (a : ZMod q) * (g : ZMod q) ^ j + (2 * (q - s) : ℕ) := by
          dsimp [vNat]
          rw [ZMod.natCast_mod]
          push_cast
          rw [ZMod.natCast_mod, Nat.cast_pow]
        dsimp
        rw [← hvCast]
        constructor
        · intro hz
          apply hv0
          have hval := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hq)] at hval
          exact hval
        · intro hz
          apply hvk
          rw [← powMod_zmod 8 vNat k q (by omega)] at hz
          have hval := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (powMod_lt 8 vNat k q hq),
            Nat.mod_eq_of_lt ht] at hval
          exact hval
      · exact hrest j (by omega) (by omega)

private def rejectRow (r : ℕ) (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (q, s, k, g) := row
  let a := powMod 9 (1 + s) r q
  let b := powMod 9 (1 + (q - s)) r q
  let target := powMod 8 b k q
  let v0 := (2 * (q - s)) % q
  v0 != 0 && powMod 8 v0 k q != target && checkU k q s k g a target (1 % q)

private theorem split_impossible {p r : ℕ} {x : ℤ} {z : Zsqrtd 2}
    (hp : 0 < p) (hr512 : r < 512)
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * z ^ p)
    (row : ℕ × ℕ × ℕ × ℕ) (hvalid : checkRow p row = true) (hrej : rejectRow r row = true) :
    False := by
  obtain ⟨q, s, k, g⟩ := row
  unfold checkRow at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨hqrel, hkpos, hk256, hsq, hs2⟩, hqprime⟩, hord⟩ := hvalid
  have hqp : q.Prime := isOddPrime_spec q hqprime
  have hqpos : 0 < q := hqp.pos
  let : Fact q.Prime := ⟨hqp⟩
  let : NeZero k := ⟨hkpos.ne'⟩
  have hord' : checkOrders (k - 1) q g (g ^ 1 % q) = true := by simpa [pow_one] using hord
  obtain ⟨hgk, hgne⟩ := checkOrders_spec (k - 1) q g 1 hord'
  rw [show 1 + (k - 1) = k by omega] at hgk hgne
  have hroot : IsPrimitiveRoot (g : ZMod q) k := by
    refine IsPrimitiveRoot.mk_of_lt _ hkpos ?_ (fun j hj hjk => ?_)
    · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hgk, ZMod.natCast_mod, Nat.cast_one]
    · intro hz
      apply hgne j hj hjk
      have hv := congrArg ZMod.val hz
      rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.val_natCast, ZMod.val_natCast] at hv
      exact hv
  have hs' : (s : ZMod q) * s = (2 : ℤ) := by
    have hh := congrArg (fun n : ℕ => (n : ZMod q)) hs2
    simpa [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat] using hh
  let f₁ : Zsqrtd 2 →+* ZMod q := Zsqrtd.lift ⟨s, hs'⟩
  let f₂ : Zsqrtd 2 →+* ZMod q := Zsqrtd.lift ⟨-(s : ZMod q), by simpa using hs'⟩
  have h₁ := congrArg f₁ h
  have h₂ := congrArg f₂ h
  simp only [map_mul, map_pow] at h₁ h₂
  have H : (1 + (s : ZMod q)) ^ r * f₁ z ^ p - 2 * s =
      (1 - (s : ZMod q)) ^ r * f₂ z ^ p := by
    change (x : ZMod q) + (1 : ℤ) * (s : ZMod q) =
      ((1 : ℤ) + (1 : ℤ) * (s : ZMod q)) ^ r * f₁ z ^ p at h₁
    change (x : ZMod q) + (1 : ℤ) * -(s : ZMod q) =
      ((1 : ℤ) + (1 : ℤ) * -(s : ZMod q)) ^ r * f₂ z ^ p at h₂
    push_cast at h₁ h₂
    simp only [one_mul] at h₁ h₂
    calc
      _ = (x : ZMod q) - s := by rw [← h₁]; ring
      _ = _ := by simpa only [sub_eq_add_neg] using h₂
  have pth_to_k (v : ZMod q) (hne : v ≠ 0) : (v ^ p) ^ k = 1 := by
    rw [← pow_mul, mul_comm p, ← show q - 1 = k * p by omega]
    exact ZMod.pow_card_sub_one_eq_one hne
  unfold rejectRow at hrej
  simp only [Bool.and_eq_true, bne_iff_ne] at hrej
  obtain ⟨⟨hv0ne, hv0k⟩, hcu⟩ := hrej
  have hqs : ((q - s : ℕ) : ZMod q) = -(s : ZMod q) := by
    rw [Nat.cast_sub hsq.le, ZMod.natCast_self, zero_sub]
  have haCast : (powMod 9 (1 + s) r q : ZMod q) = (1 + (s : ZMod q)) ^ r := by
    rw [powMod_zmod 9 (1 + s) r q hr512]; push_cast; rfl
  have hbCast : (powMod 9 (1 + (q - s)) r q : ZMod q) = (1 - (s : ZMod q)) ^ r := by
    rw [powMod_zmod 9 (1 + (q - s)) r q hr512]; push_cast; rw [hqs, sub_eq_add_neg]
  have htCast : (powMod 8 (powMod 9 (1 + (q - s)) r q) k q : ZMod q) =
      ((1 - (s : ZMod q)) ^ r) ^ k := by
    rw [powMod_zmod 8 _ k q hk256, hbCast]
  have htLt : powMod 8 (powMod 9 (1 + (q - s)) r q) k q < q := powMod_lt 8 _ k q hqpos
  by_cases hz1 : f₁ z = 0
  · have hH0 : (-2 * (s : ZMod q)) = (1 - (s : ZMod q)) ^ r * f₂ z ^ p := by
      rw [hz1, zero_pow hp.ne', mul_zero, zero_sub] at H
      simpa [neg_mul] using H
    let v0 := (2 * (q - s)) % q
    have hv0Cast : (v0 : ZMod q) = -2 * (s : ZMod q) := by
      dsimp [v0]; rw [ZMod.natCast_mod]; push_cast; rw [hqs]; ring
    have hv0nz : (v0 : ZMod q) ≠ 0 := by
      intro hz
      apply hv0ne
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hqpos)] at hval
      exact hval
    have hv0knz : (v0 : ZMod q) ^ k ≠ ((1 - (s : ZMod q)) ^ r) ^ k := by
      intro hz
      apply hv0k
      rw [← powMod_zmod 8 v0 k q hk256, ← htCast] at hz
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (powMod_lt 8 v0 k q hqpos),
        Nat.mod_eq_of_lt htLt] at hval
      exact hval
    rw [hv0Cast, hH0] at hv0nz hv0knz
    have hz2 : f₂ z ≠ 0 := by intro hz; simp [hz, hp.ne'] at hv0nz
    exact hv0knz (by rw [mul_pow, pth_to_k _ hz2, mul_one])
  · obtain ⟨j, hj, hjg⟩ := hroot.eq_pow_of_pow_eq_one (pth_to_k _ hz1)
    have hcu' : checkU k q s k g (powMod 9 (1 + s) r q)
        (powMod 8 (powMod 9 (1 + (q - s)) r q) k q) (g ^ 0 % q) = true := by
      simpa [pow_zero] using hcu
    have hspec := checkU_spec k q s k g _ _ 0 hqpos hk256 htLt hcu' j (Nat.zero_le j) (by omega)
    dsimp at hspec
    have hveq : (powMod 9 (1 + s) r q : ZMod q) * (g : ZMod q) ^ j + (2 * (q - s) : ℕ) =
        (1 - (s : ZMod q)) ^ r * f₂ z ^ p := by
      rw [haCast, hjg]
      push_cast
      rw [hqs]
      calc
        _ = (1 + (s : ZMod q)) ^ r * f₁ z ^ p - 2 * s := by ring
        _ = _ := H
    rw [hveq, htCast] at hspec
    have hz2 : f₂ z ≠ 0 := by intro hz; simp [hz, hp.ne'] at hspec
    exact hspec.2 (by rw [mul_pow, pth_to_k _ hz2, mul_one])

private def coverRange : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | 0, _, _ => true
  | rem + 1, r, rows =>
    rows.any (rejectRow r) && coverRange rem (r + 1) rows

private theorem coverRange_spec (rem start : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ))
    (h : coverRange rem start rows = true) :
    ∀ r : ℕ, start ≤ r → r < start + rem → ∃ row ∈ rows, rejectRow r row = true := by
  induction rem generalizing start with
  | zero => intro r h1 h2; omega
  | succ rem ih =>
    unfold coverRange at h
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hnow, hrest⟩ := h
    intro r hr1 hr2
    by_cases heq : r = start
    · subst heq; exact hnow
    · exact ih (start + 1) hrest r (by omega) (by omega)

private def checkEntry (entry : ℕ × List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let (p, rows) := entry
  decide (p ≤ 911) && rows.all (checkRow p) && coverRange (p / 2 - 1) 2 rows

private theorem checkEntry_spec {p r : ℕ} {x : ℤ} {z : Zsqrtd 2}
    (rows : List (ℕ × ℕ × ℕ × ℕ))
    (hent : checkEntry (p, rows) = true)
    (hp : 0 < p) (hr2 : 2 ≤ r) (hr : r ≤ p / 2)
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * z ^ p) : False := by
  unfold checkEntry at hent
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hent
  obtain ⟨⟨hp911, hvalid⟩, hcov⟩ := hent
  obtain ⟨row, hrow, hrej⟩ := coverRange_spec (p / 2 - 1) 2 rows hcov r hr2 (by omega)
  exact split_impossible hp (by omega) h row (hvalid row hrow) hrej

private theorem checkChunk_spec {p r : ℕ} {x : ℤ} {z : Zsqrtd 2}
    (chunk : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)))
    (hchunk : chunk.all checkEntry = true)
    (hmem : p ∈ chunk.map Prod.fst)
    (hp : 0 < p) (hr2 : 2 ≤ r) (hr : r ≤ p / 2)
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * z ^ p) : False := by
  obtain ⟨⟨p', rows⟩, hmem', hp'⟩ := List.mem_map.mp hmem
  dsimp at hp'
  subst hp'
  exact checkEntry_spec rows (List.all_eq_true.mp hchunk _ hmem') hp hr2 hr h

private def chunk0 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (61, [(367, 79, 6, 84), (977, 212, 16, 52)]),
  (67, [(1609, 275, 24, 182), (3217, 790, 48, 274), (4423, 1026, 66, 80), (7103, 3440, 106, 102), (7639, 1109, 114, 588), (11927, 3054, 178, 188)]),
  (71, [(569, 201, 8, 76), (1847, 43, 26, 191)]),
  (89, [(2137, 364, 24, 105), (2671, 468, 30, 881), (5519, 1747, 62, 234), (7121, 3200, 80, 212)]),
  (109, [(2399, 49, 22, 364), (2617, 707, 24, 513), (5233, 1116, 48, 344)]),
  (113, [(1583, 232, 14, 261), (2713, 1100, 24, 531), (3617, 1598, 32, 634), (9041, 965, 80, 588)]),
  (137, [(823, 284, 6, 175), (1097, 407, 8, 79)]),
  (139, [(2503, 1080, 18, 223), (5839, 1225, 42, 299), (6673, 792, 48, 755)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk0_box : PLift (chunk0.all checkEntry = true) := ⟨rfl⟩

private def chunk1 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (157, [(3769, 1137, 24, 917), (7537, 1906, 48, 199), (15073, 2687, 96, 359), (14759, 2180, 94, 559)]),
  (163, [(2609, 788, 16, 460), (6521, 1547, 40, 157), (15649, 5106, 96, 858)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk1_box : PLift (chunk1.all checkEntry = true) := ⟨rfl⟩

private def chunk2 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (167, [(8017, 1556, 48, 2077), (16033, 705, 96, 1217), (15031, 4277, 90, 252), (24049, 11293, 144, 158), (21377, 2198, 128, 826)]),
  (181, [(1087, 33, 6, 258), (5431, 2618, 30, 902)]),
  (191, [(383, 137, 2, 382), (6113, 774, 32, 131)]),
  (211, [(2111, 898, 10, 325), (8863, 1959, 42, 838)]),
  (229, [(5039, 71, 22, 115), (6871, 2318, 30, 654), (9161, 3850, 40, 1329)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk2_box : PLift (chunk2.all checkEntry = true) := ⟨rfl⟩

private def chunk3 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (233, [(1399, 650, 6, 391), (7457, 1335, 32, 508)]),
  (239, [(479, 187, 2, 478), (1913, 617, 8, 305)]),
  (257, [(1543, 606, 6, 682), (9767, 4382, 38, 2134)]),
  (263, [(11047, 673, 42, 1695), (13151, 2975, 50, 52), (19463, 522, 74, 185)]),
  (277, [(1663, 568, 6, 319), (8311, 3843, 30, 75)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk3_box : PLift (chunk3.all checkEntry = true) := ⟨rfl⟩

private def chunk4 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (281, [(8431, 2047, 30, 786), (15737, 1115, 56, 265), (20233, 6210, 72, 141), (22481, 8211, 80, 583)]),
  (283, [(6793, 1036, 24, 943), (9623, 572, 34, 123), (11321, 4232, 40, 120)]),
  (307, [(5527, 2358, 18, 2106), (7369, 2202, 24, 1423)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk4_box : PLift (chunk4.all checkEntry = true) := ⟨rfl⟩

private def chunk5 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (311, [(8087, 3553, 26, 458), (13063, 5793, 42, 1977), (14929, 4491, 48, 19)]),
  (331, [(5297, 1306, 16, 385), (13903, 755, 42, 2112)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk5_box : PLift (chunk5.all checkEntry = true) := ⟨rfl⟩

private def chunk6 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (349, [(8377, 3263, 24, 1214), (30713, 2885, 88, 212), (41183, 4862, 118, 42)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk6_box : PLift (chunk6.all checkEntry = true) := ⟨rfl⟩

private def chunk7 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (353, [(4943, 696, 14, 3215), (36007, 710, 102, 2911), (33889, 12243, 96, 1150), (47303, 17890, 134, 1006)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk7_box : PLift (chunk7.all checkEntry = true) := ⟨rfl⟩

private def chunk8 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (359, [(719, 324, 2, 718), (11489, 4111, 32, 488)]),
  (373, [(2239, 503, 6, 296), (17159, 131, 46, 904)]),
  (379, [(6823, 2025, 18, 3191), (15161, 6208, 40, 202)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk8_box : PLift (chunk8.all checkEntry = true) := ⟨rfl⟩

private def chunk9 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (383, [(16087, 3322, 42, 2367), (34471, 12402, 90, 2930), (46727, 18114, 122, 950)]),
  (397, [(2383, 778, 6, 1104), (6353, 2499, 16, 161)]),
  (401, [(3209, 999, 8, 22), (19249, 3185, 48, 2099)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk9_box : PLift (chunk9.all checkEntry = true) := ⟨rfl⟩

private def chunk10 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (421, [(6737, 457, 16, 1480), (30313, 6416, 72, 701), (32839, 5305, 78, 1101)]),
  (431, [(863, 251, 2, 862), (3449, 877, 8, 76)]),
  (449, [(3593, 1355, 8, 799), (6287, 1192, 14, 279)]),
  (479, [(3833, 826, 8, 19), (8623, 2409, 18, 3236), (11497, 597, 24, 2023)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk10_box : PLift (chunk10.all checkEntry = true) := ⟨rfl⟩

private def chunk11 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (499, [(19961, 4743, 40, 1256), (20959, 4795, 42, 925)]),
  (503, [(12073, 2520, 24, 145), (16097, 4056, 32, 377), (40241, 16453, 80, 2316)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk11_box : PLift (chunk11.all checkEntry = true) := ⟨rfl⟩

private def chunk12 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (521, [(16673, 4661, 32, 604), (32303, 1048, 62, 278), (40639, 14583, 78, 14)]),
  (523, [(5231, 1505, 10, 2181), (8369, 3734, 16, 253), (12553, 2874, 24, 1045)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk12_box : PLift (chunk12.all checkEntry = true) := ⟨rfl⟩

private def chunk13 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (541, [(11903, 3542, 22, 796), (16231, 7810, 30, 368), (25969, 9373, 48, 1943)]),
  (547, [(5471, 1722, 10, 905), (8753, 1176, 16, 573)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk13_box : PLift (chunk13.all checkEntry = true) := ⟨rfl⟩

private def chunk14 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (569, [(30727, 6195, 54, 840), (35279, 3323, 62, 1184), (44383, 19214, 78, 4045)]),
  (571, [(5711, 529, 10, 3421), (9137, 1878, 16, 720)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk14_box : PLift (chunk14.all checkEntry = true) := ⟨rfl⟩

private def chunk15 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (593, [(3559, 1575, 6, 1436), (17791, 3024, 30, 2102)]),
  (599, [(4793, 1565, 8, 192), (28753, 4990, 48, 487), (62297, 9855, 104, 462)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk15_box : PLift (chunk15.all checkEntry = true) := ⟨rfl⟩

private def chunk16 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (613, [(13487, 5941, 22, 591), (14713, 5821, 24, 2752)]),
  (617, [(4937, 1758, 8, 95), (23447, 11043, 38, 2205)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk16_box : PLift (chunk16.all checkEntry = true) := ⟨rfl⟩

private def chunk17 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (619, [(25999, 2424, 42, 2609), (55711, 15510, 90, 2480), (80471, 9699, 130, 2817)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk17_box : PLift (chunk17.all checkEntry = true) := ⟨rfl⟩

private def chunk18 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (641, [(3847, 787, 6, 1893), (19231, 3144, 30, 15), (24359, 6307, 38, 1973)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk18_box : PLift (chunk18.all checkEntry = true) := ⟨rfl⟩

private def chunk19 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (643, [(10289, 3978, 16, 83), (21863, 3375, 34, 993), (61729, 13114, 96, 3689)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk19_box : PLift (chunk19.all checkEntry = true) := ⟨rfl⟩

private def chunk20 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (647, [(16823, 1284, 26, 1854), (42703, 3513, 66, 1191), (58231, 24814, 90, 1506)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk20_box : PLift (chunk20.all checkEntry = true) := ⟨rfl⟩

private def chunk21 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (661, [(3967, 63, 6, 889), (14543, 6250, 22, 978)]),
  (691, [(6911, 806, 10, 761), (11057, 2377, 16, 1289), (29023, 4549, 42, 1305)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk21_box : PLift (chunk21.all checkEntry = true) := ⟨rfl⟩

private def chunk22 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (709, [(34033, 14029, 48, 103), (38287, 10328, 54, 2128), (45377, 3005, 64, 221)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk22_box : PLift (chunk22.all checkEntry = true) := ⟨rfl⟩

private def chunk23 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (719, [(1439, 527, 2, 1438), (35951, 6933, 50, 269), (17257, 5497, 24, 3003)]),
  (733, [(16127, 127, 22, 3534), (21991, 1399, 30, 2042)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk23_box : PLift (chunk23.all checkEntry = true) := ⟨rfl⟩

private def chunk24 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (739, [(17737, 1206, 24, 654), (25127, 8714, 34, 53)]),
  (743, [(1487, 159, 2, 1486), (19319, 139, 26, 1869)]),
  (757, [(12113, 2646, 16, 2338), (18169, 3791, 24, 2177)]),
  (761, [(4567, 791, 6, 1113), (6089, 2127, 8, 1798)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk24_box : PLift (chunk24.all checkEntry = true) := ⟨rfl⟩

private def chunk25 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (787, [(26759, 5669, 34, 1548), (31481, 6922, 40, 1093), (69257, 3136, 88, 192)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk25_box : PLift (chunk25.all checkEntry = true) := ⟨rfl⟩

private def chunk26 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (809, [(6473, 2612, 8, 91), (19417, 5262, 24, 385)]),
  (811, [(8111, 887, 10, 837), (32441, 10059, 40, 1155)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk26_box : PLift (chunk26.all checkEntry = true) := ⟨rfl⟩

private def chunk27 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (829, [(33161, 12082, 40, 923), (58031, 11558, 70, 213), (64663, 26999, 78, 2204)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk27_box : PLift (chunk27.all checkEntry = true) := ⟨rfl⟩

private def chunk28 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (839, [(26849, 12851, 32, 259), (67121, 18886, 80, 6428)]),
  (853, [(5119, 295, 6, 1683), (13649, 5964, 16, 2719)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk28_box : PLift (chunk28.all checkEntry = true) := ⟨rfl⟩

private def chunk29 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (857, [(6857, 1735, 8, 596), (46279, 14370, 54, 1844), (102841, 10252, 120, 1942)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk29_box : PLift (chunk29.all checkEntry = true) := ⟨rfl⟩

private def chunk30 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (859, [(29207, 13844, 34, 751), (34361, 11750, 40, 3482), (41233, 6402, 48, 1887)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk30_box : PLift (chunk30.all checkEntry = true) := ⟨rfl⟩

private def chunk31 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (863, [(27617, 8940, 32, 808), (43151, 2014, 50, 89)]),
  (877, [(14033, 1769, 16, 228), (35081, 16111, 40, 2096)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk31_box : PLift (chunk31.all checkEntry = true) := ⟨rfl⟩

private def chunk32 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (881, [(26431, 10762, 30, 1829), (33479, 6341, 38, 2059), (54623, 19149, 62, 320)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk32_box : PLift (chunk32.all checkEntry = true) := ⟨rfl⟩

private def chunk33 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (883, [(8831, 3642, 10, 1376), (37087, 8263, 42, 4905)]),
  (887, [(23063, 1030, 26, 2727), (42577, 3102, 48, 6259)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk33_box : PLift (chunk33.all checkEntry = true) := ⟨rfl⟩

private def chunk34 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
[
  (907, [(30839, 5963, 34, 6657), (59863, 26633, 66, 1417)]),
  (911, [(1823, 855, 2, 1822), (23687, 1834, 26, 206)])
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def chunk34_box : PLift (chunk34.all checkEntry = true) := ⟨rfl⟩

private def targetPrimes : List ℕ := [61, 67, 71, 89, 109, 113, 137, 139, 157, 163, 167, 181, 191, 211, 229, 233, 239, 257, 263, 277, 281, 283, 307, 311, 331, 349, 353, 359, 373, 379, 383, 397, 401, 421, 431, 449, 479, 499, 503, 521, 523, 541, 547, 569, 571, 593, 599, 613, 617, 619, 641, 643, 647, 661, 691, 709, 719, 733, 739, 743, 757, 761, 787, 809, 811, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911]


private def hasSmallDiv (n : ℕ) : Bool :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).any fun d => decide (d < n ∧ n % d = 0)

private theorem not_prime_of_hasSmallDiv {n : ℕ} (h : hasSmallDiv n = true) : ¬ n.Prime := by
  unfold hasSmallDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hdmem, hd⟩ := h
  simp only [decide_eq_true_eq] at hd
  have hd2 : 2 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
    rcases hdmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro hp
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hd.2
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
private theorem mem_targetPrimes {p : ℕ} (hp : p.Prime) (hlo : 17 ≤ p) (hhi : p ≤ 911)
    (hm : p % 24 ∈ ([13, 17, 19, 23] : List ℕ))
    (hns : p ∉ ([17, 19, 23, 37, 41, 43, 47] : List ℕ)) :
    p ∈ targetPrimes := by
  have hcheck : (List.range 912).all (fun n =>
      !(decide (17 ≤ n) &&
        ([13, 17, 19, 23] : List ℕ).contains (n % 24) &&
        !([17, 19, 23, 37, 41, 43, 47] : List ℕ).contains n &&
        !targetPrimes.contains n) || hasSmallDiv n) = true := by rfl
  by_contra hnot
  have h := List.all_eq_true.mp hcheck p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Bool.not_eq_false', List.contains_iff_mem] at h
  rcases h with (((h1 | h2) | h3) | h4) | h5
  · omega
  · exact Bool.false_ne_true (h2.symm.trans (List.contains_iff_mem.mpr hm))
  · exact hns h3
  · exact hnot h4
  · exact not_prime_of_hasSmallDiv h5 hp

private theorem sieve77_impossible {p r : ℕ} {x : ℤ} {z : Zsqrtd 2}
    (hp : p.Prime) (hlo : 17 ≤ p) (hhi : p ≤ 911)
    (hm : p % 24 ∈ ([13, 17, 19, 23] : List ℕ))
    (hns : p ∉ ([17, 19, 23, 37, 41, 43, 47] : List ℕ))
    (hr2 : 2 ≤ r) (hr : r ≤ p / 2)
    (h : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * z ^ p) : False := by
  have hmem := mem_targetPrimes hp hlo hhi hm hns

  have hsplit : p ∈ chunk0.map Prod.fst ∨ p ∈ chunk1.map Prod.fst ∨ p ∈ chunk2.map Prod.fst ∨ p ∈ chunk3.map Prod.fst ∨ p ∈ chunk4.map Prod.fst ∨ p ∈ chunk5.map Prod.fst ∨ p ∈ chunk6.map Prod.fst ∨ p ∈ chunk7.map Prod.fst ∨ p ∈ chunk8.map Prod.fst ∨ p ∈ chunk9.map Prod.fst ∨ p ∈ chunk10.map Prod.fst ∨ p ∈ chunk11.map Prod.fst ∨ p ∈ chunk12.map Prod.fst ∨ p ∈ chunk13.map Prod.fst ∨ p ∈ chunk14.map Prod.fst ∨ p ∈ chunk15.map Prod.fst ∨ p ∈ chunk16.map Prod.fst ∨ p ∈ chunk17.map Prod.fst ∨ p ∈ chunk18.map Prod.fst ∨ p ∈ chunk19.map Prod.fst ∨ p ∈ chunk20.map Prod.fst ∨ p ∈ chunk21.map Prod.fst ∨ p ∈ chunk22.map Prod.fst ∨ p ∈ chunk23.map Prod.fst ∨ p ∈ chunk24.map Prod.fst ∨ p ∈ chunk25.map Prod.fst ∨ p ∈ chunk26.map Prod.fst ∨ p ∈ chunk27.map Prod.fst ∨ p ∈ chunk28.map Prod.fst ∨ p ∈ chunk29.map Prod.fst ∨ p ∈ chunk30.map Prod.fst ∨ p ∈ chunk31.map Prod.fst ∨ p ∈ chunk32.map Prod.fst ∨ p ∈ chunk33.map Prod.fst ∨ p ∈ chunk34.map Prod.fst := by

    have hall : targetPrimes = chunk0.map Prod.fst ++ chunk1.map Prod.fst ++ chunk2.map Prod.fst ++ chunk3.map Prod.fst ++ chunk4.map Prod.fst ++ chunk5.map Prod.fst ++ chunk6.map Prod.fst ++ chunk7.map Prod.fst ++ chunk8.map Prod.fst ++ chunk9.map Prod.fst ++ chunk10.map Prod.fst ++ chunk11.map Prod.fst ++ chunk12.map Prod.fst ++ chunk13.map Prod.fst ++ chunk14.map Prod.fst ++ chunk15.map Prod.fst ++ chunk16.map Prod.fst ++ chunk17.map Prod.fst ++ chunk18.map Prod.fst ++ chunk19.map Prod.fst ++ chunk20.map Prod.fst ++ chunk21.map Prod.fst ++ chunk22.map Prod.fst ++ chunk23.map Prod.fst ++ chunk24.map Prod.fst ++ chunk25.map Prod.fst ++ chunk26.map Prod.fst ++ chunk27.map Prod.fst ++ chunk28.map Prod.fst ++ chunk29.map Prod.fst ++ chunk30.map Prod.fst ++ chunk31.map Prod.fst ++ chunk32.map Prod.fst ++ chunk33.map Prod.fst ++ chunk34.map Prod.fst := by rfl

    rw [hall] at hmem

    simpa only [List.mem_append, or_assoc] using hmem

  rcases hsplit with hc0 | hc1 | hc2 | hc3 | hc4 | hc5 | hc6 | hc7 | hc8 | hc9 | hc10 | hc11 | hc12 | hc13 | hc14 | hc15 | hc16 | hc17 | hc18 | hc19 | hc20 | hc21 | hc22 | hc23 | hc24 | hc25 | hc26 | hc27 | hc28 | hc29 | hc30 | hc31 | hc32 | hc33 | hc34

  · exact checkChunk_spec chunk0 chunk0_box.down hc0 hp.pos hr2 hr h

  · exact checkChunk_spec chunk1 chunk1_box.down hc1 hp.pos hr2 hr h

  · exact checkChunk_spec chunk2 chunk2_box.down hc2 hp.pos hr2 hr h

  · exact checkChunk_spec chunk3 chunk3_box.down hc3 hp.pos hr2 hr h

  · exact checkChunk_spec chunk4 chunk4_box.down hc4 hp.pos hr2 hr h

  · exact checkChunk_spec chunk5 chunk5_box.down hc5 hp.pos hr2 hr h

  · exact checkChunk_spec chunk6 chunk6_box.down hc6 hp.pos hr2 hr h

  · exact checkChunk_spec chunk7 chunk7_box.down hc7 hp.pos hr2 hr h

  · exact checkChunk_spec chunk8 chunk8_box.down hc8 hp.pos hr2 hr h

  · exact checkChunk_spec chunk9 chunk9_box.down hc9 hp.pos hr2 hr h

  · exact checkChunk_spec chunk10 chunk10_box.down hc10 hp.pos hr2 hr h

  · exact checkChunk_spec chunk11 chunk11_box.down hc11 hp.pos hr2 hr h

  · exact checkChunk_spec chunk12 chunk12_box.down hc12 hp.pos hr2 hr h

  · exact checkChunk_spec chunk13 chunk13_box.down hc13 hp.pos hr2 hr h

  · exact checkChunk_spec chunk14 chunk14_box.down hc14 hp.pos hr2 hr h

  · exact checkChunk_spec chunk15 chunk15_box.down hc15 hp.pos hr2 hr h

  · exact checkChunk_spec chunk16 chunk16_box.down hc16 hp.pos hr2 hr h

  · exact checkChunk_spec chunk17 chunk17_box.down hc17 hp.pos hr2 hr h

  · exact checkChunk_spec chunk18 chunk18_box.down hc18 hp.pos hr2 hr h

  · exact checkChunk_spec chunk19 chunk19_box.down hc19 hp.pos hr2 hr h

  · exact checkChunk_spec chunk20 chunk20_box.down hc20 hp.pos hr2 hr h

  · exact checkChunk_spec chunk21 chunk21_box.down hc21 hp.pos hr2 hr h

  · exact checkChunk_spec chunk22 chunk22_box.down hc22 hp.pos hr2 hr h

  · exact checkChunk_spec chunk23 chunk23_box.down hc23 hp.pos hr2 hr h

  · exact checkChunk_spec chunk24 chunk24_box.down hc24 hp.pos hr2 hr h

  · exact checkChunk_spec chunk25 chunk25_box.down hc25 hp.pos hr2 hr h

  · exact checkChunk_spec chunk26 chunk26_box.down hc26 hp.pos hr2 hr h

  · exact checkChunk_spec chunk27 chunk27_box.down hc27 hp.pos hr2 hr h

  · exact checkChunk_spec chunk28 chunk28_box.down hc28 hp.pos hr2 hr h

  · exact checkChunk_spec chunk29 chunk29_box.down hc29 hp.pos hr2 hr h

  · exact checkChunk_spec chunk30 chunk30_box.down hc30 hp.pos hr2 hr h

  · exact checkChunk_spec chunk31 chunk31_box.down hc31 hp.pos hr2 hr h

  · exact checkChunk_spec chunk32 chunk32_box.down hc32 hp.pos hr2 hr h

  · exact checkChunk_spec chunk33 chunk33_box.down hc33 hp.pos hr2 hr h

  · exact checkChunk_spec chunk34 chunk34_box.down hc34 hp.pos hr2 hr h


end

theorem main : H1 → H2 → OMA.R_LebesgueNagell_lebesgue_nagell_R2.H3 := by
  intro h1 h2 p r z hp hlo hhi hm hr2 hr hcase hnorm him
  let x := ((⟨1, 1⟩ : Zsqrtd 2) ^ r * z ^ p).re
  have hz : (⟨x, 1⟩ : Zsqrtd 2) = (⟨1, 1⟩ : Zsqrtd 2) ^ r * z ^ p :=
    Zsqrtd.ext rfl him.symm
  rcases hcase with hns | ⟨rfl, hr19⟩ | ⟨rfl, rfl⟩
  · exact sieve77_impossible hp hlo hhi hm hns hr2 hr hz
  · have heq := norm_eq_of_factor (by decide : Odd 19) hz
    exact h1 x ((-1 : ℤ) ^ r * z.norm) hnorm heq (x19 hr19 hz)
  · have heq := norm_eq_of_factor (by decide : Odd 47) hz
    exact h2 x ((-1 : ℤ) ^ 14 * z.norm) hnorm heq (x47 hz)

end OMA.R_LebesgueNagell_lebesgue_nagell_R2_H3_R1
