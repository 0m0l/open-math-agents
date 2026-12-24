import OMAStatements.S_mo_61300
import Mathlib

open OMA.S_mo_61300

namespace OMA.P_mo_61300

lemma nat_scale (q : Nat) {n : Nat} (a : Fin n → Nat) :
    sumNat (fun i => q * a i) = q * sumNat a := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp [sumNat, ih, Nat.mul_add]

lemma iter_red {R : Type} [CommRing R] {p : Nat}
    (red : ∀ x : R, x ^ p = 0 → x = 0) (x : R) (e : Nat)
    (h : x ^ (p ^ e) = 0) : x = 0 := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ p e, pow_mul] at h
    exact ih (red _ h)

lemma shifted (R : Type) [CommRing R] (d p e m Δ : Nat)
    (hp : 2 ≤ p) (hΔ : Δ < p ^ e) (red : ∀ x : R, x ^ p = 0 → x = 0)
    (ξ : (Fin (d + 1) → Nat) → R) (supp : IsTopCechClass d m ξ) :
    IsTopCechClass d (p ^ e * m - Δ) (frobShiftTopCech d p e Δ ξ) ∧
    ((∀ b, frobShiftTopCech d p e Δ ξ b = 0) → ∀ a, ξ a = 0) := by
  let q := p ^ e
  let z : Fin (d + 1) := 0
  let decode (b : Fin (d + 1) → Nat) (i : Fin (d + 1)) :=
    if i.val = 0 then (b z + Δ) / q else b i / q
  have hq : 0 < q := pow_pos (by omega) _
  change Δ < q at hΔ
  constructor
  · intro b hb
    dsimp only [frobShiftTopCech]
    split
    next h =>
      change (b z + Δ) % q = 0 ∧ (∀ i : Fin d, b i.succ % q = 0) at h
      change ξ (decode b) ^ q = 0
      have hzero : q * decode b z = b z + Δ := by
        simpa [decode, z, h.1] using Nat.mod_add_div (b z + Δ) q
      have hsucc (i : Fin d) : q * decode b i.succ = b i.succ := by
        simpa [decode, h.2 i] using Nat.mod_add_div (b i.succ) q
      have hs : q * sumNat (decode b) = sumNat b + Δ := by
        change q * (decode b z + sumNat (fun i : Fin d => decode b i.succ)) =
          b z + sumNat (fun i : Fin d => b i.succ) + Δ
        simp only [Nat.mul_add, hzero, ← nat_scale, hsucc]
        omega
      have hn : ¬ IsNegBasis d m (decode b) := by
        intro ha
        apply hb
        refine ⟨?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · have hm := Nat.mul_le_mul_left q (ha.1 z)
            rw [hzero, Nat.mul_one] at hm
            exact show 1 ≤ b z by omega
          · have hm := Nat.mul_le_mul_left q (ha.1 j.succ)
            rw [hsucc, Nat.mul_one] at hm
            omega
        · rw [ha.2] at hs
          change sumNat b = q * m - Δ
          omega
      rw [supp _ hn, zero_pow (by omega : q ≠ 0)]
    next => rfl
  · intro kill a
    by_cases ha : IsNegBasis d m a
    · have hmul : Δ ≤ q * a z := by
        have hm := Nat.mul_le_mul_left q (ha.1 z)
        rw [Nat.mul_one] at hm
        omega
      let b : Fin (d + 1) → Nat := Fin.cases (q * a z - Δ) (fun i => q * a i.succ)
      have hb0 : b z + Δ = q * a z := Nat.sub_add_cancel hmul
      have hbS (i : Fin d) : b i.succ = q * a i.succ := by simp [b]
      have hd : decode b = a := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · change (b z + Δ) / q = a z
          rw [hb0, Nat.mul_div_cancel_left _ hq]
        · simpa [decode, hbS] using Nat.mul_div_cancel_left (a j.succ) hq
      have hz := kill b
      change (if (b z + Δ) % q = 0 ∧ (∀ i : Fin d, b i.succ % q = 0)
        then ξ (decode b) ^ q else 0) = 0 at hz
      simp [hb0, hbS, hd] at hz
      exact iter_red red (ξ a) e hz
    · exact supp _ ha

@[simp] lemma at0 (x y z : Nat) : tripleNat x y z 0 = x := rfl
@[simp] lemma at1 (x y z : Nat) : tripleNat x y z 1 = y := rfl
@[simp] lemma at2 (x y z : Nat) : tripleNat x y z 2 = z := rfl

lemma triple_eta (a : Fin 3 → Nat) : tripleNat (a 0) (a 1) (a 2) = a := by
  funext i
  fin_cases i <;> rfl

lemma quintic_detect {R : Type} [CommRing R] (red : ∀ x : R, x ^ 2 = 0 → x = 0)
    (m : Nat) (ξ : (Fin 3 → Nat) → R) (kill : ∀ b, frobFermatQuintic m ξ b = 0)
    (x y z : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hs : x + y + z = m + 5)
    (h : 3 ≤ x ∨ 3 ≤ y ∨ 3 ≤ z) : ξ (tripleNat x y z) = 0 := by
  apply red
  rcases h with h | h | h
  · have hk := kill (tripleNat (2 * x - 5) (2 * y) (2 * z))
    simp only [frobFermatQuintic, at0, at1, at2] at hk
    have hp : (2 * x - 5) % 2 = 1 := by omega
    have hd : (2 * x - 5 + 5) / 2 = x := by omega
    have hs' : 1 ≤ 2 * x - 5 ∧ 1 ≤ 2 * y ∧ 1 ≤ 2 * z ∧
        2 * x - 5 + 2 * y + 2 * z = 2 * m + 5 := by omega
    simpa [hs', hp, hd] using hk
  · have hk := kill (tripleNat (2 * x) (2 * y - 5) (2 * z))
    simp only [frobFermatQuintic, at0, at1, at2] at hk
    have hp : (2 * y - 5) % 2 = 1 := by omega
    have hd : (2 * y - 5 + 5) / 2 = y := by omega
    have hs' : 1 ≤ 2 * x ∧ 1 ≤ 2 * y - 5 ∧ 1 ≤ 2 * z ∧
        2 * x + (2 * y - 5) + 2 * z = 2 * m + 5 := by omega
    simpa [hs', hp, hd] using hk
  · have hk := kill (tripleNat (2 * x) (2 * y) (2 * z - 5))
    simp only [frobFermatQuintic, at0, at1, at2] at hk
    have hp : (2 * z - 5) % 2 = 1 := by omega
    have hd : (2 * z - 5 + 5) / 2 = z := by omega
    have hs' : 1 ≤ 2 * x ∧ 1 ≤ 2 * y ∧ 1 ≤ 2 * z - 5 ∧
        2 * x + 2 * y + (2 * z - 5) = 2 * m + 5 := by omega
    simpa [hs', hp, hd] using hk

lemma quintic_center {R : Type} [CommRing R] (ξ : (Fin 3 → Nat) → R)
    (h : ∀ a, a ≠ tripleNat 2 2 2 → ξ a = 0) (m : Nat) (b : Fin 3 → Nat) :
    frobFermatQuintic m ξ b = 0 := by
  dsimp only [frobFermatQuintic]
  split
  next hb =>
    change 1 ≤ b 0 ∧ 1 ≤ b 1 ∧ 1 ≤ b 2 ∧ b 0 + b 1 + b 2 = 2 * m + 5 at hb
    have hx : tripleNat ((b 0 + 5) / 2) (b 1 / 2) (b 2 / 2) ≠ tripleNat 2 2 2 := by
      intro he
      have hh := congrFun he 0
      simp only [at0] at hh
      omega
    have hy : tripleNat (b 0 / 2) ((b 1 + 5) / 2) (b 2 / 2) ≠ tripleNat 2 2 2 := by
      intro he
      have hh := congrFun he 1
      simp only [at1] at hh
      omega
    have hz : tripleNat (b 0 / 2) (b 1 / 2) ((b 2 + 5) / 2) ≠ tripleNat 2 2 2 := by
      intro he
      have hh := congrFun he 2
      simp only [at2] at hh
      omega
    simp [h _ hx, h _ hy, h _ hz]
  next => rfl

lemma basis_sum {m : Nat} {a : Fin 3 → Nat} (h : IsNegBasis 2 m a) :
    a 0 + a 1 + a 2 = m := by
  have hs := h.2
  change a 0 + (a 1 + (a 2 + 0)) = m at hs
  omega

lemma sum_as_finset {R : Type} [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp [sumFin, Fin.sum_univ_succ, ih]

end OMA.P_mo_61300

open OMA.P_mo_61300

theorem OMA.solution : type_of% @OMA.S_mo_61300.main := by
  classical
  refine ⟨shifted, ?_, ?_, ?_, ?_⟩
  · intro R inst h2 h01 red
    have h5 : (5 : R) = 1 := by linear_combination (norm := ring) 2 * h2
    have clean (x : R) (hx : 5 * x ^ 4 = 0) : x = 0 := by
      apply red
      apply red
      simpa [← pow_mul, h5] using hx
    refine ⟨fun x y z hx hy hz => ⟨clean _ hx, clean _ hy, clean _ hz⟩, ?_, ?_⟩
    · let t := tripleNat 2 2 2
      let δ (a : Fin 3 → Nat) : R := if a = t then 1 else 0
      have ht : IsNegBasis 2 6 t := by
        refine ⟨?_, rfl⟩
        intro i
        fin_cases i <;> decide
      refine ⟨δ, ?_, ⟨t, by simpa [δ] using h01⟩, quintic_center δ (fun a ha => if_neg ha) 1, ?_⟩
      · intro a ha
        have hn : a ≠ t := fun he => ha (he ▸ ht)
        simp [δ, hn]
      · intro ξ supp
        constructor
        · intro kill
          refine ⟨ξ t, fun a => ?_⟩
          by_cases h : a = t
          · simp [δ, h]
          · simp only [δ, if_neg h, mul_zero]
            by_cases ha : IsNegBasis 2 6 a
            · have hs := basis_sum ha
              have hex : 3 ≤ a 0 ∨ 3 ≤ a 1 ∨ 3 ≤ a 2 := by
                by_contra! hn
                apply h
                have h0 := ha.1 0
                have h1 := ha.1 1
                have h2 := ha.1 2
                rw [← triple_eta a]
                change tripleNat (a 0) (a 1) (a 2) = tripleNat 2 2 2
                congr 1 <;> omega
              rw [← triple_eta a]
              exact quintic_detect red 1 ξ kill _ _ _ (ha.1 0) (ha.1 1) (ha.1 2) hs hex
            · exact supp _ ha
        · rintro ⟨c, hc⟩
          apply quintic_center
          intro a h
          rw [hc]
          simp [δ, t, h]
    · intro m hm ξ supp kill a
      by_cases ha : IsNegBasis 2 (m + 5) a
      · have hs := basis_sum ha
        rw [← triple_eta a]
        exact quintic_detect red m ξ kill _ _ _ (ha.1 0) (ha.1 1) (ha.1 2) hs (by omega)
      · exact supp _ ha
  · intro R inst red
    constructor
    · intro ξ supp b
      dsimp only [frobPlaneCubic]
      split
      next h =>
        change 1 ≤ b 0 ∧ 1 ≤ b 1 ∧ 1 ≤ b 2 ∧ b 0 + b 1 + b 2 = 3 at h
        obtain ⟨h0, h1, h2⟩ : b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 1 := by omega
        simp [h0, h1, h2]
      next => rfl
    · intro ξ supp kill a
      by_cases ha : IsNegBasis 2 3 a
      · have hs := basis_sum ha
        have h0 := ha.1 0
        have h1 := ha.1 1
        have h2 := ha.1 2
        have he : a = tripleNat 1 1 1 := by
          rw [← triple_eta a]
          congr 1 <;> omega
        apply red
        simpa [frobPlaneCubic, he] using kill (tripleNat 1 1 1)
      · exact supp _ ha
  · intro V z F hz e1 e2 he x hx
    induction he with
    | refl => exact hx
    | step he ih => rw [iterMap, ih, hz]
  · intro R inst n m M φ
    have pairing (η : Fin m → R) (ξ : Fin n → R) :
        sumFin (fun i => η i * semilinearFrob M φ ξ i) =
        sumFin (fun j => cartierTrace M η j * φ (ξ j)) := by
      simp only [semilinearFrob, cartierTrace, sum_as_finset, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have injective (red : ∀ x : R, φ x = 0 → x = 0)
        (onto : ∀ w : Fin n → R, ∃ η, cartierTrace M η = w)
        (ξ : Fin n → R) (kill : ∀ i, semilinearFrob M φ ξ i = 0) (j : Fin n) : ξ j = 0 := by
      apply red
      obtain ⟨η, hη⟩ := onto (fun i => if i = j then 1 else 0)
      have h := pairing η ξ
      simp [kill, hη, sum_as_finset, ite_mul] at h
      exact h.symm
    refine ⟨pairing, injective, ?_⟩
    rintro h01 red ⟨ξ, ⟨j, hj⟩, kill⟩ onto
    exact hj (injective red onto ξ kill j)
