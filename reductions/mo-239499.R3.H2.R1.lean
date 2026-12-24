import OMAReductions.R_mo_239499_R3
import Mathlib

-- Credit: @TexanJimBo
-- For N = x²+4 passing the test with p² dividing N, write N = p²m.
-- The half gcd d forces p² to divide 2^d+1. The kernel checks the
-- small-base sieve and the first 8192 periods at the exceptional 1093.
namespace OMA.R_mo_239499_R3_H2_R1

open OMA.R_mo_239499_R3


lemma oddSquareEight {x : ℕ} (h : x%2 = 1) : (x^2)%8 = 1 := by
  rw [Nat.pow_mod]
  have hh : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
  rcases hh with h|h|h|h <;> rw [h]

-- Removing the repeated square changes the half exponent by a multiple of p−1.
lemma stripSquare {p m : ℕ} (hp : p.Prime) (ho : Odd p) (hm : Odd m)
    (h : p^2*m ∣ 2^((p^2*m-1)/2)+1) :
    (2 : ZMod (p^2))^((m-1)/2) = -1 := by
  have hodd := Nat.odd_iff.mp ((ho.pow : Odd (p^2)).mul hm)
  have hf := primePowerFermat hodd hp (by decide : 0 < 2) (dvd_mul_right _ m) h
  have he : (p^2*m-1)/2 = (p-1)*((p/2+1)*m)+(m-1)/2 := by
    have h₁ : 2*(p/2+1) = p+1 := by have := Nat.odd_iff.mp ho; omega
    have h₂ : 2*((m-1)/2)+1 = m := by have := Nat.odd_iff.mp hm; omega
    have h₃ : p-1+1 = p := Nat.sub_add_cancel hp.one_lt.le
    have hh : 2*((p-1)*((p/2+1)*m)+(m-1)/2)+1 = p^2*m := by
      calc
        _ = (p-1)*(2*(p/2+1))*m + (2*((m-1)/2)+1) := by ring
        _ = (p-1)*(p+1)*m+m := by rw [h₁, h₂]
        _ = p^2*m := by linear_combination (p+1)*m*h₃
    omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_mul_right (p^2) m).trans h)
  push_cast at hz
  rw [he, pow_add, pow_mul, hf, one_pow, one_mul] at hz
  exact add_eq_zero_iff_eq_neg.mp hz

-- At the half gcd d we still get the negative sign, since the divided
-- exponent is odd. This reduces the possible p to repeated divisors of 2^d+1.
lemma signedGcd {p m : ℕ} (hp : p.Prime) (hp4 : p%4=1) (hm8 : m%8=5)
    (h : p^2*m ∣ 2^((p^2*m-1)/2)+1) :
    let d := Nat.gcd ((p-1)/2) ((m-1)/2)
    d%4=2 ∧ p^2 ∣ 2^d+1 := by
  intro d
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hm : Odd m := Nat.odd_iff.mpr (by omega)
  have hs := stripSquare hp ho hm h
  have hf := primePowerFermat (Nat.odd_iff.mp ((ho.pow : Odd (p^2)).mul hm)) hp
    (by decide : 0 < 2) (dvd_mul_right _ m) h
  have hg : (2 : ZMod (p^2))^(2*d) = 1 := by
    rw [show 2*d = Nat.gcd (p-1) (m-1) by
      dsimp only [d]
      rw [← Nat.gcd_mul_left, show 2*((p-1)/2)=p-1 by omega, show 2*((m-1)/2)=m-1 by omega]]
    apply orderOf_dvd_iff_pow_eq_one.mp
    refine Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hf) (orderOf_dvd_of_pow_eq_one ?_)
    rw [show m-1 = (m-1)/2*2 by omega, pow_mul, hs]
    norm_num
  have he : 2 ∣ d := Nat.dvd_gcd (by omega) (by omega)
  have hd : d ∣ (m-1)/2 := Nat.gcd_dvd_right _ _
  have h4 : ¬ 4 ∣ (m-1)/2 := by omega
  have hn : ¬ 4 ∣ d := fun h' => h4 (h'.trans hd)
  refine ⟨by omega, ?_⟩
  obtain ⟨k,hk⟩ := hd
  have hko : ¬ 2 ∣ k := by
    intro heven
    exact h4 (hk.symm ▸ Nat.mul_dvd_mul he heven)
  have heq : (m-1)/2 = 2*d*(k/2)+d := by
    calc
      _ = d*(2*(k/2)+1) := by rw [show 2*(k/2)+1=k by omega, hk]
      _ = _ := by ring
  rw [heq, pow_add, pow_mul, hg, one_pow, one_mul] at hs
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hs, neg_add_cancel]



lemma intervalScan (a b : ℕ) (f : ℕ → Bool)
    (h : Nat.rec (motive := fun _ => Bool) true (fun j r => r && f (a+j)) (b-a) = true)
    (i : ℕ) (hl : a ≤ i) (hr : i < b) : f i = true := by
  let scan := Nat.rec (motive := fun _ => Bool) true (fun j r => r && f (a+j))
  have go (n : ℕ) (hn : scan n = true) (lt : i < a+n) : f i = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (scan n && f (a+n)) = true at hn
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hn
      rcases lt_or_eq_of_le (show i ≤ a+n by omega) with hlt | heq
      · exact ih h₁ hlt
      · rw [heq]; exact h₂
  exact go _ h (by omega)

lemma joinRange {P : ℕ → Prop} {a b c : ℕ}
    (l : ∀ i, a ≤ i → i < b → P i) (r : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := by
  intro i hi hi'
  rcases lt_or_ge i b with hl | hr
  · exact l i hi hl
  · exact r i hr hi'

-- Evaluate 2^e modulo m in base 32, using one recursive call per digit.
lemma windowCorrect (m t e : ℕ) (he : e < 32^t) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m)
      (fun _ f x => (f (x/32) ^ 32 * 2^(x%32)) % m) t e = 2^e % m := by
  induction t generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    rw [pow_zero]
    rfl
  | succ t ih =>
    have ht : e/32 < 32^t := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [← pow_succ])
    change ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m)
      (fun _ f x => (f (x/32) ^ 32 * 2^(x%32)) % m) t (e/32)) ^ 32 * 2^(e%32)) % m = _
    rw [ih _ ht]
    conv_rhs => rw [← Nat.div_add_mod e 32, pow_add, mul_comm 32, pow_mul]
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

lemma nondivWindow (m : ℕ) (he : (m-1)/2 < 32^17)
    (h : ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m)
      (fun _ f x => (f (x/32) ^ 32 * 2^(x%32)) % m) 17 ((m-1)/2) + 1)%m != 0) = true) :
    ¬ m ∣ 2^((m-1)/2)+1 := by
  rw [windowCorrect _ _ _ he, Nat.mod_add_mod] at h
  exact fun hd => (bne_iff_ne.mp h) (Nat.mod_eq_zero_of_dvd hd)

set_option maxRecDepth 6000 in
lemma testBlock (a b : ℕ) (hb : b ≤ 8192)
    (h : Nat.rec (motive := fun _ => Bool) true (fun j r => r &&
      [59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203].all
        (fun v : ℕ =>
          let m := 4 + (217426118*(a+j)+v)^2
          let e := (m-1)/2
          let z := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m)
            (fun _ f x => (f (x/32) ^ 32 * 2^(x%32)) % m) 17 e
          (z+1)%m != 0)) (b-a) = true) :
    ∀ j, a ≤ j → j < b → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
      let m := 4 + (217426118*j+v)^2
      ¬ m ∣ 2^((m-1)/2)+1 := by
  intro j hlo hhi v hv m
  have checked := intervalScan a b (fun i => [59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203].all
        (fun v : ℕ =>
          let m := 4 + (217426118*i+v)^2
          let e := (m-1)/2
          let z := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m)
            (fun _ f x => (f (x/32) ^ 32 * 2^(x%32)) % m) 17 e
          (z+1)%m != 0)) h j hlo hhi
  have here := List.all_eq_true.mp checked v hv
  have hv' : v ≤ 158146203 := by simp at hv; omega
  have hm : m ≤ 4 + (217426118*8192+158146203)^2 :=
    Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 2) _
  have he : (m-1)/2 < 32^17 := by omega
  exact nondivWindow m he here


lemma order1093 : orderOf (2 : ZMod 1093) = 364 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
  intro p hp hd
  rw [show (364:ℕ) = 2 * (2 * (7 * 13)) by decide] at hd
  simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

lemma residuePower {x c m : ℕ} (h : m ∣ x^2+c) :
    ((x%m)^2+c)%m = 0 := by
  rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.add_mod]
  exact Nat.mod_eq_zero_of_dvd h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
lemma roots1093 (x : ℕ) (h : 1093^2 ∣ 4 + x^2) :
    x%1194649 ∈ ([452535,742114] : List ℕ) := by
  have h1 : 1093 ∣ x^2+4 := (by decide : 1093 ∣ 1093^2).trans (by rwa [add_comm])
  have h2 : 1194649 ∣ x^2+4 := by rw [add_comm]; exact h
  let y := x%1194649
  have h3 : (y^2+4)%1194649 = 0 := residuePower h2
  have h4 : ((y%1093)^2+4)%1093 = 0 := by
    dsimp only [y]
    rw [Nat.mod_mod_of_dvd _ (by decide : 1093 ∣ 1194649)]
    exact residuePower h1
  have first := intervalScan 0 1093 (fun a =>
    ((a^2+4)%1093 != 0) || (a == 33) || (a == 1060))
    (by decide +kernel) (y%1093) (Nat.zero_le _) (Nat.mod_lt _ (by decide))
  have ha : y%1093 ∈ ([33,1060] : List ℕ) := by
    simpa [h4] using first
  have hy : y < 1194649 := Nat.mod_lt _ (by decide)
  have second := intervalScan 0 1093 (fun j => [33,1060].all (fun a : ℕ =>
    let v := 1093*j+a
    ((v^2+4)%1194649 != 0) || (v == 452535) || (v == 742114)))
    (by decide +kernel) (y/1093) (Nat.zero_le _) (by omega)
  have hv := List.all_eq_true.mp second _ ha
  simp only [Nat.div_add_mod, h3] at hv
  simpa using hv

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma crt1093 (x : ℕ) (h : 1093^2 ∣ 4+x^2) (ho : 182 ∣ x^2+3) :
    x%217426118 ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ) := by
  let y := x%217426118
  have hy : y < 217426118 := Nat.mod_lt _ (by decide)
  have ha : y%1194649 ∈ ([452535,742114] : List ℕ) := by
    dsimp only [y]
    rw [Nat.mod_mod_of_dvd _ (by decide : 1194649 ∣ 217426118)]
    exact roots1093 x h
  have hz : (y^2+3)%182 = 0 := by
    rw [Nat.add_mod, Nat.pow_mod]
    dsimp only [y]
    rw [Nat.mod_mod_of_dvd _ (by decide : 182 ∣ 217426118),
      ← Nat.pow_mod, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd ho
  have check := intervalScan 0 182 (fun j => [452535,742114].all (fun a : ℕ =>
    let v := 1194649*j+a
    ((v^2+3)%182 != 0) || decide (v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ))))
    (by decide +kernel) (y/1194649) (Nat.zero_le _) (by omega)
  have hv := List.all_eq_true.mp check _ ha
  simp only [Nat.div_add_mod, hz] at hv
  simpa using hv

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 12000 in
lemma rootBound :
    ∀ j, 0 ≤ j → j < 8192 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
      let m := 4 + (217426118*j+v)^2
      ¬ m ∣ 2^((m-1)/2)+1 := by
  have rootRun0 :
      ∀ j, 0 ≤ j → j < 128 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun128 :
      ∀ j, 128 ≤ j → j < 256 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun256 :
      ∀ j, 256 ≤ j → j < 384 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun384 :
      ∀ j, 384 ≤ j → j < 512 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun512 :
      ∀ j, 512 ≤ j → j < 640 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun640 :
      ∀ j, 640 ≤ j → j < 768 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun768 :
      ∀ j, 768 ≤ j → j < 896 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun896 :
      ∀ j, 896 ≤ j → j < 1024 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun1024 :
      ∀ j, 1024 ≤ j → j < 1152 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun1152 :
      ∀ j, 1152 ≤ j → j < 1280 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun1280 :
      ∀ j, 1280 ≤ j → j < 1408 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun1408 :
      ∀ j, 1408 ≤ j → j < 1536 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun1536 :
      ∀ j, 1536 ≤ j → j < 1664 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun1664 :
      ∀ j, 1664 ≤ j → j < 1792 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun1792 :
      ∀ j, 1792 ≤ j → j < 1920 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun1920 :
      ∀ j, 1920 ≤ j → j < 2048 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun2048 :
      ∀ j, 2048 ≤ j → j < 2176 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun2176 :
      ∀ j, 2176 ≤ j → j < 2304 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun2304 :
      ∀ j, 2304 ≤ j → j < 2432 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun2432 :
      ∀ j, 2432 ≤ j → j < 2560 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun2560 :
      ∀ j, 2560 ≤ j → j < 2688 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun2688 :
      ∀ j, 2688 ≤ j → j < 2816 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun2816 :
      ∀ j, 2816 ≤ j → j < 2944 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun2944 :
      ∀ j, 2944 ≤ j → j < 3072 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun3072 :
      ∀ j, 3072 ≤ j → j < 3200 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun3200 :
      ∀ j, 3200 ≤ j → j < 3328 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun3328 :
      ∀ j, 3328 ≤ j → j < 3456 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun3456 :
      ∀ j, 3456 ≤ j → j < 3584 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun3584 :
      ∀ j, 3584 ≤ j → j < 3712 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun3712 :
      ∀ j, 3712 ≤ j → j < 3840 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun3840 :
      ∀ j, 3840 ≤ j → j < 3968 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun3968 :
      ∀ j, 3968 ≤ j → j < 4096 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun4096 :
      ∀ j, 4096 ≤ j → j < 4224 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun4224 :
      ∀ j, 4224 ≤ j → j < 4352 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun4352 :
      ∀ j, 4352 ≤ j → j < 4480 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun4480 :
      ∀ j, 4480 ≤ j → j < 4608 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun4608 :
      ∀ j, 4608 ≤ j → j < 4736 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun4736 :
      ∀ j, 4736 ≤ j → j < 4864 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun4864 :
      ∀ j, 4864 ≤ j → j < 4992 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun4992 :
      ∀ j, 4992 ≤ j → j < 5120 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun5120 :
      ∀ j, 5120 ≤ j → j < 5248 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun5248 :
      ∀ j, 5248 ≤ j → j < 5376 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun5376 :
      ∀ j, 5376 ≤ j → j < 5504 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun5504 :
      ∀ j, 5504 ≤ j → j < 5632 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun5632 :
      ∀ j, 5632 ≤ j → j < 5760 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun5760 :
      ∀ j, 5760 ≤ j → j < 5888 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun5888 :
      ∀ j, 5888 ≤ j → j < 6016 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun6016 :
      ∀ j, 6016 ≤ j → j < 6144 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun6144 :
      ∀ j, 6144 ≤ j → j < 6272 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun6272 :
      ∀ j, 6272 ≤ j → j < 6400 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun6400 :
      ∀ j, 6400 ≤ j → j < 6528 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun6528 :
      ∀ j, 6528 ≤ j → j < 6656 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun6656 :
      ∀ j, 6656 ≤ j → j < 6784 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun6784 :
      ∀ j, 6784 ≤ j → j < 6912 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun6912 :
      ∀ j, 6912 ≤ j → j < 7040 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun7040 :
      ∀ j, 7040 ≤ j → j < 7168 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun7168 :
      ∀ j, 7168 ≤ j → j < 7296 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun7296 :
      ∀ j, 7296 ≤ j → j < 7424 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun7424 :
      ∀ j, 7424 ≤ j → j < 7552 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun7552 :
      ∀ j, 7552 ≤ j → j < 7680 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun7680 :
      ∀ j, 7680 ≤ j → j < 7808 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun7808 :
      ∀ j, 7808 ≤ j → j < 7936 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun7936 :
      ∀ j, 7936 ≤ j → j < 8064 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  have rootRun8064 :
      ∀ j, 8064 ≤ j → j < 8192 → ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
        let m := 4 + (217426118*j+v)^2
        ¬ m ∣ 2^((m-1)/2)+1 := by
    apply testBlock _ _ (by decide)
    decide +kernel
  exact (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange rootRun0 rootRun128) (joinRange rootRun256 rootRun384)) (joinRange (joinRange rootRun512 rootRun640) (joinRange rootRun768 rootRun896))) (joinRange (joinRange (joinRange rootRun1024 rootRun1152) (joinRange rootRun1280 rootRun1408)) (joinRange (joinRange rootRun1536 rootRun1664) (joinRange rootRun1792 rootRun1920)))) (joinRange (joinRange (joinRange (joinRange rootRun2048 rootRun2176) (joinRange rootRun2304 rootRun2432)) (joinRange (joinRange rootRun2560 rootRun2688) (joinRange rootRun2816 rootRun2944))) (joinRange (joinRange (joinRange rootRun3072 rootRun3200) (joinRange rootRun3328 rootRun3456)) (joinRange (joinRange rootRun3584 rootRun3712) (joinRange rootRun3840 rootRun3968))))) (joinRange (joinRange (joinRange (joinRange (joinRange rootRun4096 rootRun4224) (joinRange rootRun4352 rootRun4480)) (joinRange (joinRange rootRun4608 rootRun4736) (joinRange rootRun4864 rootRun4992))) (joinRange (joinRange (joinRange rootRun5120 rootRun5248) (joinRange rootRun5376 rootRun5504)) (joinRange (joinRange rootRun5632 rootRun5760) (joinRange rootRun5888 rootRun6016)))) (joinRange (joinRange (joinRange (joinRange rootRun6144 rootRun6272) (joinRange rootRun6400 rootRun6528)) (joinRange (joinRange rootRun6656 rootRun6784) (joinRange rootRun6912 rootRun7040))) (joinRange (joinRange (joinRange rootRun7168 rootRun7296) (joinRange rootRun7424 rootRun7552)) (joinRange (joinRange rootRun7680 rootRun7808) (joinRange rootRun7936 rootRun8064))))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 12000 in
lemma baseBound : ∀ i, 1 ≤ i → i < 65537 →
    (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
  have baseRun1 : ∀ i, 1 ≤ i → i < 513 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 1 513 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun513 : ∀ i, 513 ≤ i → i < 1025 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 513 1025 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun1025 : ∀ i, 1025 ≤ i → i < 1537 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 1025 1537 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun1537 : ∀ i, 1537 ≤ i → i < 2049 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 1537 2049 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun2049 : ∀ i, 2049 ≤ i → i < 2561 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 2049 2561 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun2561 : ∀ i, 2561 ≤ i → i < 3073 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 2561 3073 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun3073 : ∀ i, 3073 ≤ i → i < 3585 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 3073 3585 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun3585 : ∀ i, 3585 ≤ i → i < 4097 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 3585 4097 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun4097 : ∀ i, 4097 ≤ i → i < 4609 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 4097 4609 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun4609 : ∀ i, 4609 ≤ i → i < 5121 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 4609 5121 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun5121 : ∀ i, 5121 ≤ i → i < 5633 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 5121 5633 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun5633 : ∀ i, 5633 ≤ i → i < 6145 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 5633 6145 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun6145 : ∀ i, 6145 ≤ i → i < 6657 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 6145 6657 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun6657 : ∀ i, 6657 ≤ i → i < 7169 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 6657 7169 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun7169 : ∀ i, 7169 ≤ i → i < 7681 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 7169 7681 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun7681 : ∀ i, 7681 ≤ i → i < 8193 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 7681 8193 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun8193 : ∀ i, 8193 ≤ i → i < 8705 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 8193 8705 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun8705 : ∀ i, 8705 ≤ i → i < 9217 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 8705 9217 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun9217 : ∀ i, 9217 ≤ i → i < 9729 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 9217 9729 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun9729 : ∀ i, 9729 ≤ i → i < 10241 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 9729 10241 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun10241 : ∀ i, 10241 ≤ i → i < 10753 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 10241 10753 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun10753 : ∀ i, 10753 ≤ i → i < 11265 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 10753 11265 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun11265 : ∀ i, 11265 ≤ i → i < 11777 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 11265 11777 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun11777 : ∀ i, 11777 ≤ i → i < 12289 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 11777 12289 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun12289 : ∀ i, 12289 ≤ i → i < 12801 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 12289 12801 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun12801 : ∀ i, 12801 ≤ i → i < 13313 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 12801 13313 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun13313 : ∀ i, 13313 ≤ i → i < 13825 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 13313 13825 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun13825 : ∀ i, 13825 ≤ i → i < 14337 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 13825 14337 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun14337 : ∀ i, 14337 ≤ i → i < 14849 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 14337 14849 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun14849 : ∀ i, 14849 ≤ i → i < 15361 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 14849 15361 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun15361 : ∀ i, 15361 ≤ i → i < 15873 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 15361 15873 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun15873 : ∀ i, 15873 ≤ i → i < 16385 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 15873 16385 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun16385 : ∀ i, 16385 ≤ i → i < 16897 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 16385 16897 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun16897 : ∀ i, 16897 ≤ i → i < 17409 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 16897 17409 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun17409 : ∀ i, 17409 ≤ i → i < 17921 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 17409 17921 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun17921 : ∀ i, 17921 ≤ i → i < 18433 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 17921 18433 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun18433 : ∀ i, 18433 ≤ i → i < 18945 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 18433 18945 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun18945 : ∀ i, 18945 ≤ i → i < 19457 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 18945 19457 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun19457 : ∀ i, 19457 ≤ i → i < 19969 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 19457 19969 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun19969 : ∀ i, 19969 ≤ i → i < 20481 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 19969 20481 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun20481 : ∀ i, 20481 ≤ i → i < 20993 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 20481 20993 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun20993 : ∀ i, 20993 ≤ i → i < 21505 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 20993 21505 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun21505 : ∀ i, 21505 ≤ i → i < 22017 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 21505 22017 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun22017 : ∀ i, 22017 ≤ i → i < 22529 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 22017 22529 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun22529 : ∀ i, 22529 ≤ i → i < 23041 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 22529 23041 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun23041 : ∀ i, 23041 ≤ i → i < 23553 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 23041 23553 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun23553 : ∀ i, 23553 ≤ i → i < 24065 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 23553 24065 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun24065 : ∀ i, 24065 ≤ i → i < 24577 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 24065 24577 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun24577 : ∀ i, 24577 ≤ i → i < 25089 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 24577 25089 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun25089 : ∀ i, 25089 ≤ i → i < 25601 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 25089 25601 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun25601 : ∀ i, 25601 ≤ i → i < 26113 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 25601 26113 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun26113 : ∀ i, 26113 ≤ i → i < 26625 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 26113 26625 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun26625 : ∀ i, 26625 ≤ i → i < 27137 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 26625 27137 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun27137 : ∀ i, 27137 ≤ i → i < 27649 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 27137 27649 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun27649 : ∀ i, 27649 ≤ i → i < 28161 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 27649 28161 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun28161 : ∀ i, 28161 ≤ i → i < 28673 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 28161 28673 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun28673 : ∀ i, 28673 ≤ i → i < 29185 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 28673 29185 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun29185 : ∀ i, 29185 ≤ i → i < 29697 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 29185 29697 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun29697 : ∀ i, 29697 ≤ i → i < 30209 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 29697 30209 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun30209 : ∀ i, 30209 ≤ i → i < 30721 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 30209 30721 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun30721 : ∀ i, 30721 ≤ i → i < 31233 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 30721 31233 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun31233 : ∀ i, 31233 ≤ i → i < 31745 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 31233 31745 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun31745 : ∀ i, 31745 ≤ i → i < 32257 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 31745 32257 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun32257 : ∀ i, 32257 ≤ i → i < 32769 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 32257 32769 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun32769 : ∀ i, 32769 ≤ i → i < 33281 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 32769 33281 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun33281 : ∀ i, 33281 ≤ i → i < 33793 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 33281 33793 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun33793 : ∀ i, 33793 ≤ i → i < 34305 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 33793 34305 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun34305 : ∀ i, 34305 ≤ i → i < 34817 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 34305 34817 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun34817 : ∀ i, 34817 ≤ i → i < 35329 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 34817 35329 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun35329 : ∀ i, 35329 ≤ i → i < 35841 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 35329 35841 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun35841 : ∀ i, 35841 ≤ i → i < 36353 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 35841 36353 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun36353 : ∀ i, 36353 ≤ i → i < 36865 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 36353 36865 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun36865 : ∀ i, 36865 ≤ i → i < 37377 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 36865 37377 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun37377 : ∀ i, 37377 ≤ i → i < 37889 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 37377 37889 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun37889 : ∀ i, 37889 ≤ i → i < 38401 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 37889 38401 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun38401 : ∀ i, 38401 ≤ i → i < 38913 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 38401 38913 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun38913 : ∀ i, 38913 ≤ i → i < 39425 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 38913 39425 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun39425 : ∀ i, 39425 ≤ i → i < 39937 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 39425 39937 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun39937 : ∀ i, 39937 ≤ i → i < 40449 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 39937 40449 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun40449 : ∀ i, 40449 ≤ i → i < 40961 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 40449 40961 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun40961 : ∀ i, 40961 ≤ i → i < 41473 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 40961 41473 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun41473 : ∀ i, 41473 ≤ i → i < 41985 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 41473 41985 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun41985 : ∀ i, 41985 ≤ i → i < 42497 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 41985 42497 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun42497 : ∀ i, 42497 ≤ i → i < 43009 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 42497 43009 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun43009 : ∀ i, 43009 ≤ i → i < 43521 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 43009 43521 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun43521 : ∀ i, 43521 ≤ i → i < 44033 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 43521 44033 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun44033 : ∀ i, 44033 ≤ i → i < 44545 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 44033 44545 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun44545 : ∀ i, 44545 ≤ i → i < 45057 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 44545 45057 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun45057 : ∀ i, 45057 ≤ i → i < 45569 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 45057 45569 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun45569 : ∀ i, 45569 ≤ i → i < 46081 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 45569 46081 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun46081 : ∀ i, 46081 ≤ i → i < 46593 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 46081 46593 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun46593 : ∀ i, 46593 ≤ i → i < 47105 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 46593 47105 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun47105 : ∀ i, 47105 ≤ i → i < 47617 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 47105 47617 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun47617 : ∀ i, 47617 ≤ i → i < 48129 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 47617 48129 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun48129 : ∀ i, 48129 ≤ i → i < 48641 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 48129 48641 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun48641 : ∀ i, 48641 ≤ i → i < 49153 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 48641 49153 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun49153 : ∀ i, 49153 ≤ i → i < 49665 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 49153 49665 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun49665 : ∀ i, 49665 ≤ i → i < 50177 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 49665 50177 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun50177 : ∀ i, 50177 ≤ i → i < 50689 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 50177 50689 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun50689 : ∀ i, 50689 ≤ i → i < 51201 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 50689 51201 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun51201 : ∀ i, 51201 ≤ i → i < 51713 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 51201 51713 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun51713 : ∀ i, 51713 ≤ i → i < 52225 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 51713 52225 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun52225 : ∀ i, 52225 ≤ i → i < 52737 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 52225 52737 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun52737 : ∀ i, 52737 ≤ i → i < 53249 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 52737 53249 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun53249 : ∀ i, 53249 ≤ i → i < 53761 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 53249 53761 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun53761 : ∀ i, 53761 ≤ i → i < 54273 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 53761 54273 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun54273 : ∀ i, 54273 ≤ i → i < 54785 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 54273 54785 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun54785 : ∀ i, 54785 ≤ i → i < 55297 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 54785 55297 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun55297 : ∀ i, 55297 ≤ i → i < 55809 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 55297 55809 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun55809 : ∀ i, 55809 ≤ i → i < 56321 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 55809 56321 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun56321 : ∀ i, 56321 ≤ i → i < 56833 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 56321 56833 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun56833 : ∀ i, 56833 ≤ i → i < 57345 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 56833 57345 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun57345 : ∀ i, 57345 ≤ i → i < 57857 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 57345 57857 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun57857 : ∀ i, 57857 ≤ i → i < 58369 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 57857 58369 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun58369 : ∀ i, 58369 ≤ i → i < 58881 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 58369 58881 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun58881 : ∀ i, 58881 ≤ i → i < 59393 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 58881 59393 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun59393 : ∀ i, 59393 ≤ i → i < 59905 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 59393 59905 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun59905 : ∀ i, 59905 ≤ i → i < 60417 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 59905 60417 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun60417 : ∀ i, 60417 ≤ i → i < 60929 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 60417 60929 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun60929 : ∀ i, 60929 ≤ i → i < 61441 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 60929 61441 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun61441 : ∀ i, 61441 ≤ i → i < 61953 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 61441 61953 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun61953 : ∀ i, 61953 ≤ i → i < 62465 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 61953 62465 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun62465 : ∀ i, 62465 ≤ i → i < 62977 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 62465 62977 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun62977 : ∀ i, 62977 ≤ i → i < 63489 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 62977 63489 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun63489 : ∀ i, 63489 ≤ i → i < 64001 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 63489 64001 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun64001 : ∀ i, 64001 ≤ i → i < 64513 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 64001 64513 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun64513 : ∀ i, 64513 ≤ i → i < 65025 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 64513 65025 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  have baseRun65025 : ∀ i, 65025 ≤ i → i < 65537 →
      (4*i+1 = 1093 ∨ (2^(4*i) : ℕ) % ((4*i+1)^2) ≠ 1) := by
    intro i hl hr
    have h := intervalScan 65025 65537 (fun j => (4*j+1 == 1093) || (2^(4*j)) % ((4*j+1)^2) != 1)
      (by decide +kernel) i hl hr
    simpa using h
  exact (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange baseRun1 baseRun513) (joinRange baseRun1025 baseRun1537)) (joinRange (joinRange baseRun2049 baseRun2561) (joinRange baseRun3073 baseRun3585))) (joinRange (joinRange (joinRange baseRun4097 baseRun4609) (joinRange baseRun5121 baseRun5633)) (joinRange (joinRange baseRun6145 baseRun6657) (joinRange baseRun7169 baseRun7681)))) (joinRange (joinRange (joinRange (joinRange baseRun8193 baseRun8705) (joinRange baseRun9217 baseRun9729)) (joinRange (joinRange baseRun10241 baseRun10753) (joinRange baseRun11265 baseRun11777))) (joinRange (joinRange (joinRange baseRun12289 baseRun12801) (joinRange baseRun13313 baseRun13825)) (joinRange (joinRange baseRun14337 baseRun14849) (joinRange baseRun15361 baseRun15873))))) (joinRange (joinRange (joinRange (joinRange (joinRange baseRun16385 baseRun16897) (joinRange baseRun17409 baseRun17921)) (joinRange (joinRange baseRun18433 baseRun18945) (joinRange baseRun19457 baseRun19969))) (joinRange (joinRange (joinRange baseRun20481 baseRun20993) (joinRange baseRun21505 baseRun22017)) (joinRange (joinRange baseRun22529 baseRun23041) (joinRange baseRun23553 baseRun24065)))) (joinRange (joinRange (joinRange (joinRange baseRun24577 baseRun25089) (joinRange baseRun25601 baseRun26113)) (joinRange (joinRange baseRun26625 baseRun27137) (joinRange baseRun27649 baseRun28161))) (joinRange (joinRange (joinRange baseRun28673 baseRun29185) (joinRange baseRun29697 baseRun30209)) (joinRange (joinRange baseRun30721 baseRun31233) (joinRange baseRun31745 baseRun32257)))))) (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange baseRun32769 baseRun33281) (joinRange baseRun33793 baseRun34305)) (joinRange (joinRange baseRun34817 baseRun35329) (joinRange baseRun35841 baseRun36353))) (joinRange (joinRange (joinRange baseRun36865 baseRun37377) (joinRange baseRun37889 baseRun38401)) (joinRange (joinRange baseRun38913 baseRun39425) (joinRange baseRun39937 baseRun40449)))) (joinRange (joinRange (joinRange (joinRange baseRun40961 baseRun41473) (joinRange baseRun41985 baseRun42497)) (joinRange (joinRange baseRun43009 baseRun43521) (joinRange baseRun44033 baseRun44545))) (joinRange (joinRange (joinRange baseRun45057 baseRun45569) (joinRange baseRun46081 baseRun46593)) (joinRange (joinRange baseRun47105 baseRun47617) (joinRange baseRun48129 baseRun48641))))) (joinRange (joinRange (joinRange (joinRange (joinRange baseRun49153 baseRun49665) (joinRange baseRun50177 baseRun50689)) (joinRange (joinRange baseRun51201 baseRun51713) (joinRange baseRun52225 baseRun52737))) (joinRange (joinRange (joinRange baseRun53249 baseRun53761) (joinRange baseRun54273 baseRun54785)) (joinRange (joinRange baseRun55297 baseRun55809) (joinRange baseRun56321 baseRun56833)))) (joinRange (joinRange (joinRange (joinRange baseRun57345 baseRun57857) (joinRange baseRun58369 baseRun58881)) (joinRange (joinRange baseRun59393 baseRun59905) (joinRange baseRun60417 baseRun60929))) (joinRange (joinRange (joinRange baseRun61441 baseRun61953) (joinRange baseRun62465 baseRun62977)) (joinRange (joinRange baseRun63489 baseRun64001) (joinRange baseRun64513 baseRun65025)))))))


/-- For the exceptional base 1093 the only remaining roots are in eight
progressions. The first 8192 full periods have been excluded. -/
def H1 : Prop :=
  ∀ t : ℕ, 8192 ≤ t →
    ∀ v ∈ ([59279915,76005001,79299369,96024455,121401663,138126749,141421117,158146203] : List ℕ),
      let N := 4 + (217426118*t+v)^2
      ¬ N ∣ 2^((N-1)/2)+1

/-- A finite search for each m. Choose d among divisors of (m-1)/2,
then p among repeated prime divisors of 2^d+1. Only a test modulo m remains. -/
def H2 : Prop :=
  ∀ m : ℕ, m%8 = 5 → ∀ d : ℕ, 38 ≤ d → d%4 = 2 → d ∣ (m-1)/2 →
    ∀ p : ℕ, p.Prime → 262145 < p → p%4 = 1 → d = Nat.gcd ((p-1)/2) ((m-1)/2) →
      p^2 ∣ 2^d+1 → IsSquare (p^2*m-4) →
      ¬ m ∣ 2^((p^2*m-1)/2)+1

lemma exceptional {x : ℕ} (h1 : H1) (h : 1093^2 ∣ 4+x^2)
    (ok : 4+x^2 ∣ 2^((4+x^2-1)/2)+1) (hx : x%2=1) : False := by
  have half : (2 : ZMod 1093)^((4+x^2-1)/2) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr
      (((by decide : 1093 ∣ 1093^2).trans h).trans ok)
    push_cast at hz
    exact add_eq_zero_iff_eq_neg.mp hz
  have hx8 := oddSquareEight hx
  have ht : 364 ∣ x^2+3 := by
    rw [← order1093]
    apply orderOf_dvd_of_pow_eq_one
    rw [show x^2+3 = (4+x^2-1)/2 * 2 by omega, pow_mul, half]
    norm_num
  have crt := crt1093 x h ((by decide : 182 ∣ 364).trans ht)
  have hh : ¬ (4 + (217426118*(x/217426118)+x%217426118)^2) ∣
      2^((4 + (217426118*(x/217426118)+x%217426118)^2-1)/2)+1 := by
    rcases lt_or_ge (x/217426118) 8192 with hlo | hhi
    · exact rootBound _ (Nat.zero_le _) hlo _ crt
    · exact h1 _ hhi _ crt
  rw [Nat.div_add_mod] at hh
  exact hh ok

lemma baseSieve {p : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (hw : (2 : ZMod (p^2))^(p-1) = 1) : p=1093 ∨ 262145 < p := by
  have htwo := hp.two_le
  by_cases hi : 262145 < p
  · exact Or.inr hi
  left
  have hw' : (2^(p-1) : ℕ) % (p^2) = 1 := by
    have hc : (2^(p-1) : ℕ) ≡ 1 [MOD p^2] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact hw)
    rw [Nat.ModEq] at hc
    rw [hc, Nat.mod_eq_of_lt (by nlinarith : 1 < p^2)]
  have s := baseBound (p/4) (by omega) (by omega)
  rw [show 4*(p/4)+1=p by omega, show 4*(p/4)=p-1 by omega] at s
  exact s.resolve_right (not_not.mpr hw')

theorem main : H1 → H2 → OMA.R_mo_239499_R3.H2 := by
  intro h1 h2 x hx
  dsimp only
  intro hsq localTest
  by_contra! lifts
  have hx8 := oddSquareEight hx
  have hx2 : (4+x^2)%2 = 1 := by omega
  have pass := (OMA.R_mo_239499_R3.exactTest hx2).mpr ⟨localTest,lifts⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p,hp,hd⟩ := hsq
  rw [← sq] at hd
  have hp4 := OMA.R_mo_239499_R3.factorModFour hx hp
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd)
  rcases baseSieve hp hp4 (lifts p 2 hp le_rfl hd) with rfl | hbig
  · exact exceptional h1 hd pass hx
  obtain ⟨m, heq⟩ := hd
  have hm : m%8 = 5 := by
    have e : (p^2*m)%8 = 5 := by rw [← heq]; omega
    rw [Nat.mul_mod, oddSquareEight (by omega : p%2=1), one_mul, Nat.mod_mod] at e
    exact e
  rw [heq] at pass
  obtain ⟨hr, hd⟩ := signedGcd hp hp4 hm pass
  let d := Nat.gcd ((p-1)/2) ((m-1)/2)
  have hl : 38 ≤ d := by
    change d%4=2 at hr
    by_contra! h
    have hm' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 36)
    have hle : p^2 ≤ 2^d+1 := Nat.le_of_dvd (Nat.succ_pos (2^d)) hd
    have hb := Nat.pow_le_pow_left hbig 2
    norm_num at hm' hb
    change (262145+1)^2 ≤ p^2 at hb
    omega
  have hs : IsSquare (p^2*m-4) := by
    refine ⟨x, ?_⟩
    rw [← heq, Nat.add_sub_cancel_left, sq]
  exact h2 m hm d hl hr (Nat.gcd_dvd_right _ _) p hp hbig hp4 rfl hd hs
    ((dvd_mul_left m (p^2)).trans pass)

end OMA.R_mo_239499_R3_H2_R1
