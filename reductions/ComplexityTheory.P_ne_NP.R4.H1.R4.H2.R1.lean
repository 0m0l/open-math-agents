import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4

/-!
# A one-sided probe for modular subset-sum collisions

Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2
Credit: @Zihanbubu. Parent collision experiment: @Eloitor.

H1 is a new hardness assumption, NOT a claimed consequence of standard LWE:
a uniform test with no false positives on noisy scalar multiples should
rarely detect shifting one random coordinate by half the modulus.
H2 is a deterministic TM2 compilation task. The test only sees d low bits
per label. It checks a bounded signed relation supplied by the machine.

The transfer below is pointwise for every secret and every bounded error.
Every successful pair gives at least one detecting coordinate. No independence
of the masks and the public word is assumed.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1
open Turing Finset

/-- A noise problem on single scalar products. Probe index r means no shift.
The test sees neither the hidden scalar, nor the noise, nor the probe index.
All sums are unnormalized counts over independent uniform choices. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
    p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  let pack := fun (d : ℕ) (y : ℕ → ℕ) =>
    (List.range (2*d)).flatMap fun i => List.ofFn fun j : Fin d => (y i).testBit j.val
  let col := fun (d : ℕ) (x : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, ((x.drop (2*d))[i*d+j]?.getD false).toNat * 2^j
  ∀ (D : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) D) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    let d := n.sqrt / 2
    let r := 2*d
    let q : ℕ := 2^d
    let Seeds := Fin q × (Fin r → Fin (q / (8*r) + 1))
    let obs := fun (z : (Fin n → Bool) × (Fin (coins.eval n) → Bool)) (θ : Seeds) (j : ℕ) =>
      let x := List.ofFn z.1
      let e := fun i => if hi : i < r then (θ.2 ⟨i,hi⟩).val else 0
      D (n, x, List.ofFn z.2, pack d (fun i =>
        θ.1.val * col d x i + e i + if i = j then q/2 else 0))
    (∀ z θ, obs z θ r = false) →
    (∑ θ : Seeds, ∑ z, ∑ j ∈ range r, (obs z θ j).toNat) * n^k <
      2^(n + coins.eval n) * Fintype.card Seeds * r

/-- Uniform compilation of a residual test. Only the low d bits are input.
For valid masks, detect a modular relation on the public coefficients whose
residual on the supplied labels is farther than q/8 from every multiple. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
    p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  let pack := fun (d : ℕ) (y : ℕ → ℕ) =>
    (List.range (2*d)).flatMap fun i => List.ofFn fun j : Fin d => (y i).testBit j.val
  let col := fun (d : ℕ) (x : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, ((x.drop (2*d))[i*d+j]?.getD false).toNat * 2^j
  let src := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (F : ℕ × List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime src id F) →
    ∃ D : ℕ × List Bool × List Bool × List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) D) ∧
    ∀ (n : ℕ) (x c : List Bool) (y : ℕ → ℕ), x.length = n →
    let d := n.sqrt / 2
    let r := 2*d
    let q : ℕ := 2^d
    let w := F (n,x,c)
    let u := w.take r
    let v := (w.drop n).take r
    let b := fun i : ℕ => ((u[i]?.getD false).toNat : ℤ) - (v[i]?.getD false).toNat
    D (n,x,c,pack d y) = true ↔
      ((q : ℤ) ∣ ∑ i ∈ range r, b i * (col d x i : ℤ)) ∧
      ¬ ∃ l : ℤ, |(∑ i ∈ range r, b i * (y i : ℤ)) - q*l| ≤ (↑(q/8) : ℤ)

lemma noise_bound (r q : ℕ) (e : ℕ → ℕ) (v : ℕ → ℤ)
    (he : ∀ i < r, e i ≤ q / (8*r)) (hv : ∀ i < r, |v i| ≤ 1) :
    |∑ i ∈ range r, v i * (e i : ℤ)| ≤ (↑(q / 8) : ℤ) := by
  have h : r * (q / (8*r)) ≤ q / 8 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    calc
      _ = q / (8*r) * (8*r) := by ring
      _ ≤ q := Nat.div_mul_le_self _ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range r, (↑(q / (8*r)) : ℤ) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, Int.abs_natCast]
      have h1 := mul_le_mul_of_nonneg_right (hv i (mem_range.mp hi))
        (Int.natCast_nonneg (e i))
      simpa using h1.trans (by rw [one_mul]; exact_mod_cast he i (mem_range.mp hi) :
        1 * (e i : ℤ) ≤ ↑(q / (8*r)))
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact_mod_cast h

lemma distant (q : ℕ) (hq : 4 ≤ q) (z k : ℤ)
    (hz : |z| ≤ (↑(q / 8) : ℤ)) (b : ℤ) (hb : b = 1 ∨ b = -1) :
    ¬ ∃ l : ℤ, |(q : ℤ)*k + z + b * (↑(q/2) : ℤ) - q*l| ≤ (↑(q/8) : ℤ) := by
  rintro ⟨l,hl⟩
  have h := abs_le.mp hz
  have h' := abs_le.mp hl
  rcases hb with rfl|rfl <;>
    rcases le_or_gt k l with le|lt
  · have := mul_le_mul_of_nonneg_left le (Int.natCast_nonneg q)
    by_cases hkl : k = l
    · subst k; omega
    · have := mul_le_mul_of_nonneg_left (show k+1 ≤ l by omega) (Int.natCast_nonneg q)
      rw [mul_add,mul_one] at this
      omega
  · have := mul_le_mul_of_nonneg_left lt.le (Int.natCast_nonneg q)
    omega
  · have := mul_le_mul_of_nonneg_left le (Int.natCast_nonneg q)
    omega
  · have := mul_le_mul_of_nonneg_left (show l+1 ≤ k by omega) (Int.natCast_nonneg q)
    rw [mul_add,mul_one] at this
    omega

lemma response (r q s j : ℕ) (a e : ℕ → ℕ) (v : ℕ → ℤ)
    (h : (q : ℤ) ∣ ∑ i ∈ range r, v i * (a i : ℤ)) :
    ∃ k : ℤ, (∑ i ∈ range r, v i *
        (↑(s*a i + e i + if i = j then q/2 else 0) : ℤ)) =
      (q : ℤ)*k + (∑ i ∈ range r, v i * (e i : ℤ)) +
        if j < r then v j * (↑(q/2) : ℤ) else 0 := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*s, ?_⟩
  have hs : (∑ i ∈ range r, if i = j then v i * (↑(q/2) : ℤ) else 0) =
      if j < r then v j * (↑(q/2) : ℤ) else 0 := by simp
  rw [← hs, ← mul_assoc, ← hk, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hij : i = j <;> simp only [hij, if_true, if_false, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] <;> ring

lemma account {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (r n k : ℕ) (hr : r ≤ n) (s : Finset X)
    (obs : X → Y → ℕ → Bool)
    (hit : ∀ z ∈ s, ∀ θ, ∃ j < r, obs z θ j = true)
    (bound : (∑ θ : Y, ∑ z : X, ∑ j ∈ range r, (obs z θ j).toNat) * n^(k+1) <
      Fintype.card X * Fintype.card Y * r) :
    s.card * n^k < Fintype.card X := by
  have low (θ : Y) : s.card ≤ ∑ z : X, ∑ j ∈ range r, (obs z θ j).toNat := by
    calc
      s.card = ∑ _z ∈ s, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ s, ∑ j ∈ range r, (obs z θ j).toNat := by
        apply sum_le_sum
        intro z hz
        obtain ⟨j,hj,hb⟩ := hit z hz θ
        have hb' := single_le_sum (f := fun i => (obs z θ i).toNat)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
        simpa [hb] using hb'
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
  have hs := sum_le_sum (s := (univ : Finset Y)) (fun θ _ => low θ)
  rw [sum_const, card_univ, smul_eq_mul] at hs
  by_contra! hf
  apply bound.not_ge
  calc
    _ ≤ (s.card * n^k) * Fintype.card Y * n :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hf) hr
    _ = (Fintype.card Y * s.card) * n^(k+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hs

lemma masks {u v : List Bool} {r : ℕ} (hu : u.length = r) (hv : v.length = r)
    (hne : u ≠ v) :
    ∃ j < r, ((u[j]?.getD false).toNat : ℤ) - (v[j]?.getD false).toNat = 1 ∨
      ((u[j]?.getD false).toNat : ℤ) - (v[j]?.getD false).toNat = -1 := by
  by_contra! h
  apply hne
  apply List.ext_getElem (hu.trans hv.symm)
  intro j hj hj'
  have hh := h j (by omega)
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at hh
  cases h1 : u[j] <;> cases h2 : v[j] <;> simp_all

lemma relation (r q : ℕ) (u v A : ℕ → ℕ)
    (h : (∑ i ∈ range r, u i * A i) % q = (∑ i ∈ range r, v i * A i) % q) :
    (q : ℤ) ∣ ∑ i ∈ range r, ((u i : ℤ) - v i) * (A i : ℤ) := by
  simp only [sub_mul, sum_sub_distrib]
  have he := (Nat.modEq_iff_dvd.mp (show (∑ i ∈ range r, v i * A i) ≡
    (∑ i ∈ range r, u i * A i) [MOD q] from h.symm))
  simpa only [Nat.cast_sum, Nat.cast_mul] using he

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4.H2 := by
  intro h1 h2 F coins hf k
  obtain ⟨D,hD,hcomp⟩ := h2 F hf
  obtain ⟨N,hN⟩ := h1 D coins hD (k+1)
  refine ⟨max N 16, ?_⟩
  intro n hn
  have hn16 : 16 ≤ n := by omega
  have hn0 : 0 < n := by omega
  let d := n.sqrt / 2
  let r := 2*d
  let q : ℕ := 2^d
  have hr : r ≤ n := OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4.width_le n
  have hq : 4 ≤ q := by
    have h4 : 4 ≤ n.sqrt := Nat.le_sqrt.mpr hn16
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ d by unfold d; omega)
  let X := (Fin n → Bool) × (Fin (coins.eval n) → Bool)
  let Y := Fin q × (Fin r → Fin (q / (8*r) + 1))
  let : Nonempty Y := ⟨⟨⟨0, by omega⟩, fun _ => 0⟩⟩
  let word := fun z : X => List.ofFn z.1
  let tape := fun z : X => List.ofFn z.2
  let A := fun (z : X) (i : ℕ) =>
    ∑ j ∈ range d, (((word z).drop r)[i*d+j]?.getD false).toNat * 2^j
  let err := fun (θ : Y) (i : ℕ) => if hi : i < r then (θ.2 ⟨i,hi⟩).val else 0
  let w := fun z => F (n,word z,tape z)
  let u := fun z => (w z).take r
  let v := fun z => ((w z).drop n).take r
  let b := fun (z : X) (i : ℕ) =>
    (((u z)[i]?.getD false).toNat : ℤ) - ((v z)[i]?.getD false).toNat
  let y := fun (z : X) (θ : Y) (j i : ℕ) =>
    θ.1.val * A z i + err θ i + if i = j then q/2 else 0
  let obs := fun (z : X) (θ : Y) (j : ℕ) =>
    D (n,word z,tape z,(List.range r).flatMap fun i =>
      List.ofFn fun l : Fin d => (y z θ j i).testBit l.val)
  have spec (z : X) (θ : Y) (j : ℕ) : obs z θ j = true ↔
      ((q : ℤ) ∣ ∑ i ∈ range r, b z i * (A z i : ℤ)) ∧
      ¬ ∃ l : ℤ, |(∑ i ∈ range r, b z i * (y z θ j i : ℤ)) - q*l| ≤ (↑(q/8) : ℤ) :=
    hcomp n (word z) (tape z) (y z θ j) (by simp [word])
  have noise (z : X) (θ : Y) :
      |∑ i ∈ range r, b z i * (err θ i : ℤ)| ≤ (↑(q/8) : ℤ) := by
    apply noise_bound
    · intro i hi
      simp only [err, dif_pos hi]
      exact Nat.le_of_lt_succ (θ.2 ⟨i,hi⟩).isLt
    · intro i _
      unfold b
      cases ((u z)[i]?.getD false) <;> cases ((v z)[i]?.getD false) <;> decide
  have clean (z : X) (θ : Y) : obs z θ r = false := by
    by_contra! bad
    obtain ⟨hd,hfar⟩ := (spec z θ r).mp (by simpa using bad)
    obtain ⟨m,hm⟩ := response r q θ.1.val r (A z) (err θ) (b z) hd
    apply hfar
    refine ⟨m, ?_⟩
    unfold y
    rw [hm, if_neg (lt_irrefl r), add_zero, add_sub_cancel_left]
    exact noise z θ
  have upper := hN n (by omega) clean
  have hcard : Fintype.card X = 2^(n + coins.eval n) := by
    simp [X, pow_add]
  let success := univ.filter fun z : X =>
    (w z).length = 2*n ∧ u z ≠ v z ∧
    (∑ i ∈ range r, ((u z)[i]?.getD false).toNat * A z i) % q =
      (∑ i ∈ range r, ((v z)[i]?.getD false).toNat * A z i) % q
  have hit : ∀ z ∈ success, ∀ θ, ∃ j < r, obs z θ j = true := by
    intro z hz θ
    obtain ⟨hw,hneq,hc⟩ := (mem_filter.mp hz).2
    have hu : (u z).length = r := by simp only [u,List.length_take,hw]; omega
    have hv : (v z).length = r := by
      simp only [v,List.length_take,List.length_drop,hw]; omega
    obtain ⟨j,hj,hb⟩ := masks hu hv hneq
    refine ⟨j,hj,(spec z θ j).mpr ?_⟩
    have hd : (q : ℤ) ∣ ∑ i ∈ range r, b z i * (A z i : ℤ) :=
      relation r q (fun i => ((u z)[i]?.getD false).toNat)
        (fun i => ((v z)[i]?.getD false).toNat) (A z) hc
    refine ⟨hd, ?_⟩
    obtain ⟨m,hm⟩ := response r q θ.1.val j (A z) (err θ) (b z) hd
    unfold y
    rw [hm, if_pos hj]
    exact distant q hq _ m (noise z θ) (b z j) hb
  have target : success.card * n^k < Fintype.card X := by
    apply account r n k hr success obs hit
    rw [hcard]
    exact upper
  rw [hcard] at target
  change (success.card : ℚ) / (2 : ℚ)^(n + coins.eval n) < 1 / (n : ℚ)^k
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast target

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1
