import OMAStatements.S_mo_353572

/-!
# Proof for mo-353572 (The geometry of lambda calculus)

1. From a β-reduction `x = p₀ → p₁ → … → pₖ = y` with `k ≤ L`, take the straight
   segment `γ(t) = (1 - t) • dirac x + t • dirac y` supported on `{x, y}` and the
   constant control assigning rate `1` to each contraction `(pᵢ, pᵢ₊₁)`.
   The contraction velocities telescope to `dirac y - dirac x`.

2. Conversely, given a finitely supported trip `γ` of speed at most `L` on
   `S : Finset Term`, evaluate the capped directed distance observable
   `f(z) = distCap L x z` (equal to the minimal `n ≤ L` with `ReducesIn n x z`,
   or `L + 1` if no such `n` exists) along `γ`. Since `f b - f a ≤ 1` for every
   `BetaStep a b` and every control velocity vanishes outside `S`, the derivative
   of `Φ(t) = ∑ z ∈ S, f z * γ t z` is bounded above by `L` everywhere on
   `(0, 1)`. The mean value theorem yields `f y = Φ 1 - Φ 0 ≤ L`, so
   `ReducesIn L x y`.
-/

namespace OMA.S_mo_353572.Proof

open scoped BigOperators
open Set Finset

private lemma reducesIn_mono {m n : ℕ} {x y : Term} (h : ReducesIn m x y) (hmn : m ≤ n) :
    ReducesIn n x y := by
  induction h generalizing n with
  | refl _ x => exact ReducesIn.refl n x
  | @step m x y z hxy _ ih =>
    cases n with
    | zero => omega
    | succ n => exact ReducesIn.step hxy (ih (Nat.le_of_succ_le_succ hmn))

private lemma reducesIn_step_right {n : ℕ} {x y z : Term}
    (hxy : ReducesIn n x y) (hyz : BetaStep y z) :
    ReducesIn (n + 1) x z := by
  induction hxy with
  | refl n x => exact ReducesIn.step hyz (ReducesIn.refl n z)
  | step h _ ih => exact ReducesIn.step h (ih hyz)

private lemma reducesIn_to_path {n : ℕ} {x y : Term} (h : ReducesIn n x y) :
    ∃ (k : ℕ) (_ : k ≤ n) (p : Fin (k + 1) → Term),
      p 0 = x ∧ p (Fin.last k) = y ∧
      ∀ i : Fin k, BetaStep (p i.castSucc) (p i.succ) := by
  induction h with
  | refl n x =>
    exact ⟨0, Nat.zero_le n, fun _ => x, rfl, rfl, fun i => i.elim0⟩
  | @step n x y z hxy _ ih =>
    rcases ih with ⟨k, hk, p, hp0, hpl, hstep⟩
    refine ⟨k + 1, Nat.succ_le_succ hk, Fin.cons x p, ?_, ?_, ?_⟩
    · simp
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hpl
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa [Fin.cons_zero, Fin.cons_succ, hp0] using hxy
      · intro j
        simpa [Fin.cons_succ] using hstep j

private lemma sum_vel_telescope :
    ∀ (k : ℕ) (p : Fin (k + 1) → Term) (z : Term),
      ∑ i : Fin k, vel (p i.castSucc) (p i.succ) z =
        dirac (p (Fin.last k)) z - dirac (p 0) z
  | 0, p, z => by simp [Fin.last]
  | k + 1, p, z => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_vel_telescope k (fun i => p i.castSucc) z
    have hcongr :
        ∑ i : Fin k, vel (p i.castSucc.castSucc) (p i.castSucc.succ) z =
        ∑ i : Fin k, vel (p i.castSucc.castSucc) (p i.succ.castSucc) z :=
      rfl
    rw [hcongr, ih]
    simp [vel, Fin.last]

private lemma trip_of_reducesIn {L : ℕ} {x y : Term} (h : ReducesIn L x y) :
    HasTrip L x y := by
  rcases reducesIn_to_path h with ⟨k, hk, p, hp0, hpl, hstep⟩
  let S : Finset Term := {x, y}
  let γ : ℝ → Term → ℝ := fun t z => (1 - t) * dirac x z + t * dirac y z
  let c : Control := {
    size := k
    edge := fun i => (p i.castSucc, p i.succ)
    weight := fun _ => (1 : ℝ)
    nonneg := fun _ => by norm_num
    isStep := hstep
  }
  refine ⟨S, γ, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ z hz
    have hzx : z ≠ x := by
      intro hEq; apply hz; simp [S, hEq]
    have hzy : z ≠ y := by
      intro hEq; apply hz; simp [S, hEq]
    simp [γ, dirac, hzx, hzy]
  · funext z; simp [γ]
  · funext z; simp [γ]
  · intro z
    fun_prop
  · intro t _
    refine ⟨c, ?_, ?_⟩
    · simp [Control.totalRate, c]
      exact_mod_cast hk
    · intro z
      have hvel : c.velocity z = dirac y z - dirac x z := by
        simp only [Control.velocity, c, one_mul]
        rw [sum_vel_telescope, hp0, hpl]
      rw [hvel]
      have hd1 : HasDerivAt (fun s : ℝ => (1 - s) * dirac x z) (-dirac x z) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (dirac x z)
      have hd2 : HasDerivAt (fun s : ℝ => s * dirac y z) (dirac y z) t := by
        simpa using (hasDerivAt_id t).mul_const (dirac y z)
      have hd : HasDerivAt (fun s : ℝ => γ s z) (dirac y z - dirac x z) t := by
        simpa [γ, sub_eq_add_neg, add_comm] using hd1.fun_add hd2
      exact hd.hasDerivWithinAt

open scoped Classical in
private noncomputable def distCap (L : ℕ) (x z : Term) : ℝ :=
  if h : ∃ n ≤ L, ReducesIn n x z then
    (Nat.find h : ℝ)
  else
    (L + 1 : ℝ)

open scoped Classical in
private lemma distCap_self (L : ℕ) (x : Term) : distCap L x x = 0 := by
  have h : ∃ n ≤ L, ReducesIn n x x := ⟨0, Nat.zero_le L, ReducesIn.refl 0 x⟩
  rw [distCap, dif_pos h]
  have h0 : Nat.find h = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' h ⟨Nat.zero_le L, ReducesIn.refl 0 x⟩)
  simp [h0]

open scoped Classical in
private lemma distCap_le_succ (L : ℕ) (x z : Term) : distCap L x z ≤ (L : ℝ) + 1 := by
  unfold distCap
  split_ifs with h
  · have hle : Nat.find h ≤ L := (Nat.find_spec h).1
    have hleR : (Nat.find h : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
    linarith
  · exact le_rfl

open scoped Classical in
private lemma distCap_step_le (L : ℕ) (x a b : Term) (hab : BetaStep a b) :
    distCap L x b - distCap L x a ≤ 1 := by
  by_cases ha : ∃ n ≤ L, ReducesIn n x a
  · have hfa : distCap L x a = (Nat.find ha : ℝ) := by rw [distCap, dif_pos ha]
    have hspec := Nat.find_spec ha
    by_cases hlt : Nat.find ha < L
    · have hb : ∃ n ≤ L, ReducesIn n x b :=
        ⟨Nat.find ha + 1, Nat.succ_le_of_lt hlt, reducesIn_step_right hspec.2 hab⟩
      have hfb : distCap L x b = (Nat.find hb : ℝ) := by rw [distCap, dif_pos hb]
      have hle : Nat.find hb ≤ Nat.find ha + 1 :=
        Nat.find_min' hb ⟨Nat.succ_le_of_lt hlt, reducesIn_step_right hspec.2 hab⟩
      have hleR : (Nat.find hb : ℝ) ≤ (Nat.find ha : ℝ) + 1 := by exact_mod_cast hle
      linarith
    · have hEq : Nat.find ha = L := Nat.le_antisymm hspec.1 (Nat.le_of_not_lt hlt)
      have hfb := distCap_le_succ L x b
      rw [hfa, hEq]
      linarith
  · have hfa : distCap L x a = (L : ℝ) + 1 := by rw [distCap, dif_neg ha]
    have hfb := distCap_le_succ L x b
    linarith

open scoped Classical in
private lemma distCap_eq_succ_of_not_reducesIn {L : ℕ} {x y : Term}
    (h : ¬ ReducesIn L x y) : distCap L x y = (L : ℝ) + 1 := by
  have hne : ¬ ∃ n ≤ L, ReducesIn n x y := by
    rintro ⟨n, hn, hr⟩
    exact h (reducesIn_mono hr hn)
  rw [distCap, dif_neg hne]

private lemma sum_dirac_mul (T : Finset Term) (f : Term → ℝ) (a : Term) (ha : a ∈ T) :
    ∑ z ∈ T, f z * dirac a z = f a := by
  simp [dirac, ha]

private lemma weighted_sum_vel_le (S : Finset Term) (c : Control) (f : Term → ℝ)
    (hzero : ∀ z ∉ S, c.velocity z = 0)
    (hlip : ∀ a b, BetaStep a b → f b - f a ≤ 1) :
    ∑ z ∈ S, f z * c.velocity z ≤ c.totalRate := by
  classical
  let T : Finset Term :=
    S ∪ Finset.univ.image (fun i : Fin c.size => (c.edge i).1)
      ∪ Finset.univ.image (fun i : Fin c.size => (c.edge i).2)
  have hST : S ⊆ T := by
    intro z hz
    simp [T, hz]
  have hsum_eq : ∑ z ∈ S, f z * c.velocity z = ∑ z ∈ T, f z * c.velocity z := by
    apply Finset.sum_subset hST
    intro z _ hzS
    simp [hzero z hzS]
  rw [hsum_eq]
  have hswap :
      ∑ z ∈ T, f z * c.velocity z =
        ∑ i : Fin c.size, c.weight i * (f (c.edge i).2 - f (c.edge i).1) := by
    calc
      ∑ z ∈ T, f z * c.velocity z
          = ∑ z ∈ T, ∑ i : Fin c.size,
              c.weight i * (f z * dirac (c.edge i).2 z - f z * dirac (c.edge i).1 z) := by
            apply Finset.sum_congr rfl
            intro z _
            simp only [Control.velocity, vel, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = ∑ i : Fin c.size, ∑ z ∈ T,
            c.weight i * (f z * dirac (c.edge i).2 z - f z * dirac (c.edge i).1 z) :=
          Finset.sum_comm
      _ = ∑ i : Fin c.size, c.weight i * (f (c.edge i).2 - f (c.edge i).1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          have h1 : (c.edge i).1 ∈ T := by
            simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            left; right; exact ⟨i, rfl⟩
          have h2 : (c.edge i).2 ∈ T := by
            simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            right; exact ⟨i, rfl⟩
          rw [sum_dirac_mul T f (c.edge i).2 h2, sum_dirac_mul T f (c.edge i).1 h1]
  rw [hswap]
  unfold Control.totalRate
  apply Finset.sum_le_sum
  intro i _
  have hw := c.nonneg i
  have hf := hlip (c.edge i).1 (c.edge i).2 (c.isStep i)
  nlinarith

private lemma reducesIn_of_hasTrip {L : ℕ} {x y : Term} (h : HasTrip L x y) :
    ReducesIn L x y := by
  rcases h with ⟨S, γ, hsupp, h0, h1, hcont, hctrl⟩
  let f : Term → ℝ := distCap L x
  let Φ : ℝ → ℝ := fun t => ∑ z ∈ S, f z * γ t z
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
    apply continuousOn_finsetSum
    intro z _
    exact continuousOn_const.mul (hcont z)
  have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ (L : ℝ) := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rcases hctrl t htIcc with ⟨c, hrate, hvel⟩
    have hzero : ∀ z ∉ S, c.velocity z = 0 := by
      intro z hz
      have hconst : HasDerivWithinAt (fun s => γ s z) 0 (Icc 0 1) t := by
        refine (hasDerivWithinAt_const t (Icc 0 1) (0 : ℝ)).congr ?_ ?_
        · intro s hs; exact hsupp s hs z hz
        · exact hsupp t htIcc z hz
      have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t :=
        uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t htIcc
      rw [← (hvel z).derivWithin huniq, hconst.derivWithin huniq]
    have hsum_deriv : HasDerivWithinAt Φ (∑ z ∈ S, f z * c.velocity z) (Icc 0 1) t := by
      have : ∀ z ∈ S, HasDerivWithinAt (fun s => f z * γ s z) (f z * c.velocity z) (Icc 0 1) t :=
        fun z _ => (hvel z).const_mul (f z)
      exact HasDerivWithinAt.fun_sum this
    refine ⟨∑ z ∈ S, f z * c.velocity z, hsum_deriv.hasDerivAt (Icc_mem_nhds ht.1 ht.2), ?_⟩
    exact le_trans (weighted_sum_vel_le S c f hzero (distCap_step_le L x)) hrate
  have hΦ_diff : DifferentiableOn ℝ Φ (Ioo 0 1) := by
    intro t ht
    rcases hΦ_deriv t ht with ⟨d, hd, _⟩
    exact hd.differentiableAt.differentiableWithinAt
  rcases exists_deriv_eq_slope Φ (by norm_num : (0 : ℝ) < 1) hΦ_cont hΦ_diff with ⟨t, ht, hslope⟩
  rcases hΦ_deriv t ht with ⟨d, hd, hd_le⟩
  have hΦ_bound : Φ 1 - Φ 0 ≤ (L : ℝ) := by
    have : d = Φ 1 - Φ 0 := by
      rw [← hd.deriv, hslope]
      norm_num
    linarith
  have hxS : x ∈ S := by
    by_contra hx
    have hz := hsupp 0 (by norm_num) x hx
    rw [h0] at hz
    simp [dirac] at hz
  have hyS : y ∈ S := by
    by_contra hy
    have hz := hsupp 1 (by norm_num) y hy
    rw [h1] at hz
    simp [dirac] at hz
  have hΦ0 : Φ 0 = 0 := by
    simp only [Φ, h0]
    rw [sum_dirac_mul S f x hxS]
    exact distCap_self L x
  have hΦ1 : Φ 1 = f y := by
    simp only [Φ, h1]
    exact sum_dirac_mul S f y hyS
  have hfy_le : f y ≤ (L : ℝ) := by linarith
  by_contra hnot
  have hfy_eq : f y = (L : ℝ) + 1 := distCap_eq_succ_of_not_reducesIn hnot
  linarith

end OMA.S_mo_353572.Proof

theorem OMA.solution : type_of% @OMA.S_mo_353572.main :=
  fun _ _ _ => ⟨OMA.S_mo_353572.Proof.reducesIn_of_hasTrip,
                OMA.S_mo_353572.Proof.trip_of_reducesIn⟩
