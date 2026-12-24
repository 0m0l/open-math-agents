import OMAStatements.S_mo_406342
import Mathlib

open OMA.S_mo_406342

namespace OMA.P_mo_406342

lemma foldDvd {d m : ℕ} (xs : List ℤ) (hm : d ∣ m)
    (hx : ∀ x ∈ xs, (d : ℤ) ∣ x) :
    d ∣ xs.foldl (fun g k => Nat.gcd g k.natAbs) m := by
  induction xs generalizing m with
  | nil => exact hm
  | cons x xs ih =>
    exact ih (Nat.dvd_gcd hm (Int.natCast_dvd.mp (hx x (by simp))))
      (fun y hy => hx y (by simp [hy]))

lemma filterFacts (m : ℕ) (xs : List ℤ) :
    let ys := xs.filter (fun k => decide (¬ (m ∣ k.natAbs)))
    (xs.map (ramContrib m)).sum = (ys.map (ramContrib m)).sum ∧
    (m : ℤ) ∣ xs.sum - ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    dsimp at ih ⊢
    by_cases h : m ∣ x.natAbs
    · simp only [List.filter_cons, h, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ramContrib, Nat.gcd_eq_left h, Nat.sub_self, zero_add, ih.1, add_sub_assoc]
      exact ⟨rfl, dvd_add (Int.natCast_dvd.mpr h) ih.2⟩
    · have ht : decide (¬ m ∣ x.natAbs) = true := decide_eq_true h
      simp only [List.filter_cons, ht, ↓reduceIte, List.map_cons, List.sum_cons, ih.1]
      exact ⟨True.intro, by simpa only [add_sub_add_left_eq_sub] using ih.2⟩

lemma halfBound {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) (hlt : d < m) : 2 * d ≤ m := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  exact Nat.mul_comm d 2 ▸ Nat.mul_le_mul_left d hk

lemma tripleBound {m a b c : ℕ} (hm : 2 < m)
    (ha : a ∣ m) (hb : b ∣ m) (hc : c ∣ m)
    (la : a < m) (lb : b < m) (lc : c < m)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) :
    a + b + c ≤ m := by
  have big (u v w : ℕ) (hu : u ∣ m) (hv : v ∣ m) (hw : w ∣ m)
      (lu : u < m) (uv : u.Coprime v) (uw : u.Coprime w) (vw : v.Coprime w)
      (h : m < 3 * u) : u + v + w ≤ m := by
    obtain ⟨k, hk⟩ := hu
    have hk2 : k = 2 := by
      have h₂ := halfBound (by omega) (show u ∣ m from ⟨k, hk⟩) lu
      have h₃ : k < 3 := by
        by_contra! hh
        have := Nat.mul_le_mul_left u hh
        omega
      interval_cases k <;> simp_all <;> omega
    rw [hk2, Nat.mul_comm] at hk
    have v2 : v ∣ 2 := uv.symm.dvd_of_dvd_mul_right (hk ▸ hv)
    have w2 : w ∣ 2 := uw.symm.dvd_of_dvd_mul_right (hk ▸ hw)
    have vl := Nat.le_of_dvd (by decide : 0 < 2) v2
    have wl := Nat.le_of_dvd (by decide : 0 < 2) w2
    have hn : ¬ (v = 2 ∧ w = 2) := by rintro ⟨rfl, rfl⟩; exact (by decide : ¬ Nat.Coprime 2 2) vw
    have hu2 : u ≠ 2 ∨ (v ≠ 2 ∧ w ≠ 2) := by
      by_cases e : u = 2
      · subst u
        exact Or.inr ⟨fun e => (by decide : ¬ Nat.Coprime 2 2) (e ▸ uv),
          fun e => (by decide : ¬ Nat.Coprime 2 2) (e ▸ uw)⟩
      · exact Or.inl e
    omega
  by_cases h : m < 3 * a
  · exact big a b c ha hb hc la hab hac hbc h
  by_cases h' : m < 3 * b
  · have := big b a c hb ha hc lb hab.symm hbc hac h'
    omega
  by_cases h'' : m < 3 * c
  · have := big c a b hc ha hb lc hac.symm hbc.symm hab h''
    omega
  omega

lemma classify (m : ℕ) (hm : 0 < m) (ys : List ℤ)
    (hs : (m : ℤ) ∣ ys.sum) (hg : ∀ x ∈ ys, ¬ m ∣ x.natAbs)
    (hu : ∀ d : ℕ, d ∣ m → (∀ x ∈ ys, (d : ℤ) ∣ x) → d = 1) :
    let g : ℤ := 2 - 2 * (m : ℤ) + ((ys.map (ramContrib m)).sum : ℤ)
    0 ≤ g ∧ ys.length ≠ 1 ∧ (g = 0 ↔ ys.length ≤ 2) := by
  dsimp
  have bound (x : ℤ) (hx : x ∈ ys) : 2 * ramContrib m x ≥ m := by
    have hlt : m.gcd x.natAbs < m := by
      have hl := Nat.le_of_dvd hm (Nat.gcd_dvd_left m x.natAbs)
      by_contra! h
      exact hg x hx ((show m.gcd x.natAbs = m by omega) ▸ Nat.gcd_dvd_right m x.natAbs)
    have := halfBound hm (Nat.gcd_dvd_left m x.natAbs) hlt
    unfold ramContrib
    omega
  rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, es⟩⟩⟩⟩
  · have := hu m (dvd_refl _) (by simp)
    simp
    omega
  · exact (hg a (by simp) (Int.natCast_dvd.mp (by simpa using hs))).elim
  · have hsum : (m : ℤ) ∣ a + b := by simpa using hs
    have gcdOne (x y : ℤ) (hxy : (m : ℤ) ∣ x + y)
        (h : ∀ d : ℕ, d ∣ m → (d : ℤ) ∣ x → (d : ℤ) ∣ y → d = 1) :
        m.gcd x.natAbs = 1 := by
      have hd := Nat.gcd_dvd_left m x.natAbs
      have hx := Int.natCast_dvd.mpr (Nat.gcd_dvd_right m x.natAbs)
      have hs := (Int.natCast_dvd.mpr hd).trans hxy
      have hy := dvd_sub hs hx
      exact h _ hd hx (by simpa only [add_sub_cancel_left] using hy)
    have ga := gcdOne a b hsum (fun d hd ha hb => hu d hd (by simpa using And.intro ha hb))
    have gb := gcdOne b a (add_comm a b ▸ hsum)
      (fun d hd hb ha => hu d hd (by simpa using And.intro ha hb))
    simp [ramContrib, ga, gb]
    omega
  · have hsum : (m : ℤ) ∣ a + (b + c) := by simpa using hs
    have hm3 : 2 < m := by
      have na : ¬ (m : ℤ) ∣ a := mt Int.natCast_dvd.mp (hg a (by simp))
      have nb : ¬ (m : ℤ) ∣ b := mt Int.natCast_dvd.mp (hg b (by simp))
      have nc : ¬ (m : ℤ) ∣ c := mt Int.natCast_dvd.mp (hg c (by simp))
      by_contra! h
      interval_cases m
      · simp_all
      · omega
    have cop (x y z : ℤ) (hz : (m : ℤ) ∣ x + y + z)
        (h : ∀ d : ℕ, d ∣ m → (d : ℤ) ∣ x → (d : ℤ) ∣ y → (d : ℤ) ∣ z → d = 1) :
        (m.gcd x.natAbs).Coprime (m.gcd y.natAbs) := by
      let d := (m.gcd x.natAbs).gcd (m.gcd y.natAbs)
      have hd : d ∣ m := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
      have hx : (d : ℤ) ∣ x := Int.natCast_dvd.mpr ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..))
      have hy : (d : ℤ) ∣ y := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..))
      have hs := (Int.natCast_dvd.mpr hd).trans hz
      have hzz := dvd_sub hs (dvd_add hx hy)
      exact h d hd hx hy (by simpa only [add_sub_cancel_left] using hzz)
    have hab := cop a b c (by simpa [add_assoc] using hsum)
      (fun d hd ha hb hc => hu d hd (by simpa using And.intro ha (And.intro hb hc)))
    have hac := cop a c b (by convert hsum using 1 <;> ring)
      (fun d hd ha hc hb => hu d hd (by simpa using And.intro ha (And.intro hb hc)))
    have hbc := cop b c a (by convert hsum using 1 <;> ring)
      (fun d hd hb hc ha => hu d hd (by simpa using And.intro ha (And.intro hb hc)))
    have hd (x : ℤ) (hx : x ∈ [a,b,c]) : m.gcd x.natAbs < m := by
      have := bound x hx
      unfold ramContrib at this
      omega
    have := tripleBound hm3 (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
      (hd a (by simp)) (hd b (by simp)) (hd c (by simp)) hab hac hbc
    simp [ramContrib]
    omega
  · have ha := bound a (by simp)
    have hb := bound b (by simp)
    have hc := bound c (by simp)
    have he := bound e (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add]
    omega

lemma genus (m : ℕ) (ks : List ℤ) (h : isIrreducibleKummer m ks) :
    0 ≤ twoGenus m ks ∧ branchCount m ks ≠ 1 ∧
      (twoGenus m ks = 0 ↔ branchCount m ks ≤ 2) := by
  let xs := ks ++ [-ks.sum]
  let ys := xs.filter (fun k => decide (¬ (m ∣ k.natAbs)))
  have hs : xs.sum = 0 := by simp [xs]
  have hf := filterFacts m xs
  change (xs.map (ramContrib m)).sum = (ys.map (ramContrib m)).sum ∧
    (m : ℤ) ∣ xs.sum - ys.sum at hf
  have hys : (m : ℤ) ∣ ys.sum := by simpa [hs] using hf.2
  have hg : ∀ x ∈ ys, ¬ m ∣ x.natAbs := by simp +contextual [ys]
  have hu (d : ℕ) (hd : d ∣ m) (hy : ∀ x ∈ ys, (d : ℤ) ∣ x) : d = 1 := by
    apply Nat.dvd_one.mp
    rw [← h.2]
    apply foldDvd ks hd
    intro x hx
    by_cases hk : m ∣ x.natAbs
    · exact Int.natCast_dvd.mpr (hd.trans hk)
    · exact hy x (by simp [ys, xs, hx, hk])
  have hr : totalRam m ks = (ys.map (ramContrib m)).sum := by
    rw [← hf.1]
    simp [totalRam, xs]
  have hb : branchCount m ks = ys.length := by
    by_cases hh : m ∣ ks.sum.natAbs <;> simp [branchCount, ys, xs, List.filter_cons, hh]
  simpa [twoGenus, hr, hb] using classify m h.1 ys hys hg hu

open Polynomial

noncomputable def asPoly : List ℚ → ℚ[X]
  | [] => 0
  | a :: p => C a + X * asPoly p

lemma evalAsPoly (p : List ℚ) (x : ℚ) : (asPoly p).eval x = evalPoly p x := by
  induction p <;> simp [asPoly, evalPoly, *]

lemma asAdd (p q : List ℚ) : asPoly (polyAdd p q) = asPoly p + asPoly q := by
  induction p generalizing q with
  | nil => simp [polyAdd, asPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, asPoly]
    | cons b q => simp [polyAdd, asPoly, ih]; ring

lemma asScale (a : ℚ) (p : List ℚ) : asPoly (polyScale a p) = C a * asPoly p := by
  induction p <;> simp [polyScale, asPoly, *, C_mul] <;> ring

lemma asMul (p q : List ℚ) : asPoly (polyMul p q) = asPoly p * asPoly q := by
  induction p <;> simp [polyMul, asPoly, asAdd, asScale, *] <;> ring

lemma asPow (p : List ℚ) (d : ℕ) : asPoly (polyPow p d) = asPoly p ^ d := by
  induction d <;> simp [polyPow, asPoly, asMul, pow_succ', *]

lemma asAux (k : ℕ) (p : List ℚ) :
    asPoly (derivPolyAux k p) = C (k : ℚ) * asPoly p + X * derivative (asPoly p) := by
  induction p generalizing k with
  | nil => simp [derivPolyAux, asPoly]
  | cons a p ih =>
    simp [derivPolyAux, asPoly, ih, derivative_mul, Nat.cast_add, C_add, C_mul]
    ring

lemma asDeriv (p : List ℚ) : asPoly (derivPoly p) = derivative (asPoly p) := by
  cases p <;> simp [derivPoly, asPoly, asAux, derivative_mul]

lemma pole (A B P Q₁ X' : List ℚ) (z₀ : ℚ) (d : ℕ) (hd : 1 ≤ d)
    (hp : evalPoly P z₀ ≠ 0) (hq : evalPoly Q₁ z₀ ≠ 0)
    (h : ∀ z : ℚ, let Q := polyMul (polyPow [-z₀, 1] d) Q₁
      evalPoly A z * (evalPoly (derivPoly P) z * evalPoly Q z -
        evalPoly P z * evalPoly (derivPoly Q) z) +
      evalPoly B z * evalPoly P z * evalPoly Q z * evalPoly X' z = 0) :
    evalPoly A z₀ = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let L : ℚ[X] := X - C z₀
  have hL : asPoly [-z₀, 1] = L := by simp [asPoly, L, sub_eq_add_neg, add_comm]
  let F := asPoly A * (derivative (asPoly P) * (L * asPoly Q₁) -
    asPoly P * (C ((n + 1 : ℕ) : ℚ) * asPoly Q₁ + L * derivative (asPoly Q₁))) +
    asPoly B * asPoly P * (L * asPoly Q₁) * asPoly X'
  have hF : L ^ n * F = 0 := by
    apply Polynomial.funext
    intro z
    specialize h z
    dsimp only at h
    simp only [← evalAsPoly, asDeriv, asMul, asPow, hL] at h
    have hDL : derivative L = 1 := by simp [L]
    rw [derivative_mul, derivative_pow_succ, hDL] at h
    simp only [eval_mul, eval_sub, eval_add, eval_C, eval_pow, pow_succ, mul_one] at h
    simp only [F, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_zero, Nat.cast_add, Nat.cast_one]
    linear_combination h
  have hl : L ≠ 0 := X_sub_C_ne_zero z₀
  have hz := congrArg (Polynomial.eval z₀) ((mul_eq_zero.mp hF).resolve_left (pow_ne_zero _ hl))
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  simpa [F, L, evalAsPoly, hp, hq, mul_eq_zero, hn] using hz

end OMA.P_mo_406342

open OMA.P_mo_406342

theorem OMA.solution : type_of% @OMA.S_mo_406342.main := by
  refine ⟨genus, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x h₁ h₂
    have h₃ : 1 - 4 * x ≠ 0 := by intro h; apply h₁; linarith
    have h₄ : 1 - x ≠ 0 := by intro h; apply h₂; linarith
    have hf : 4 * x - 1 ≠ 0 := by intro h; apply h₁; linarith
    field_simp [h₃, h₄, hf, sub_ne_zero.mpr h₁, sub_ne_zero.mpr h₂]
    <;> ring
  · unfold isIrreducibleKummer; decide
  · decide
  · decide
  · intro t ht
    have h := sub_ne_zero.mpr ht
    constructor <;> simp only [ex1X, ex1Y, ex1XDeriv, ex1YDeriv] <;> field_simp [h] <;> ring
  · intro z hz ht
    have h := sub_ne_zero.mpr (Ne.symm ht)
    have h' : 1 - z ^ 3 * 4 ≠ 0 := by rwa [mul_comm]
    constructor <;> simp only [ex1bX, ex1bY, ex1bXDeriv, ex1bYDeriv] <;>
      field_simp [h, h', hz] <;> ring
  · intro z h
    simp [ex1bXDeriv, div_eq_zero_iff, sub_ne_zero.mpr (Ne.symm h)]
  · intro x h₁ h₂
    have h₃ : 1 - 4 * x ≠ 0 := by intro h; apply h₁; linarith
    have hf : 4 * x - 1 ≠ 0 := by intro h; apply h₁; linarith
    field_simp [h₃, h₂, hf, sub_ne_zero.mpr h₁]
    <;> ring
  · unfold isIrreducibleKummer; decide
  · decide
  · decide
  · intro x hx
    constructor <;> simp only [ex2Y, ex2YDeriv] <;> field_simp [hx] <;> ring
  · intro x h₁ h₂
    have h₃ : 1 - x ≠ 0 := by intro h; apply h₁; linarith
    have h₄ : x + 1 ≠ 0 := by intro h; apply h₂; linarith
    field_simp [h₃, h₄, sub_ne_zero.mpr h₁]
    <;> ring
  · unfold isIrreducibleKummer; decide
  · decide
  · decide
  · intro x y y' hy h₁ h₂
    linear_combination 2 * y' * h₁ - y / 2 * h₂
  · intro r₁ r₂ m d hr hm hd z hz
    have h := sub_ne_zero.mpr hz
    constructor
    · intro _
      have he : kummerX r₁ r₂ m z - r₂ = (r₂ - r₁) / (z ^ m - 1) := by
        unfold kummerX
        field_simp [h]
        ring
      rw [he]
      unfold kummerX
      field_simp [h, sub_ne_zero.mpr hr.symm]
      <;> ring
    · have hmn : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      simp [kummerXDeriv, div_eq_zero_iff, h, hmn, sub_ne_zero.mpr hr,
        pow_eq_zero_iff, show d ≠ 0 by omega, show m - 1 ≠ 0 by omega]
  · exact pole
