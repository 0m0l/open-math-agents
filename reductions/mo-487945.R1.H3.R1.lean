-- Attribution: sunidhiashtekar’s 2026-12-07 brief notes and reductions/mo-487945.R1.lean in PR #224376 for the companion/torsor and Hall-sum strategy; the Lean here is newly written.
import OMAReductions.R_mo_487945_R1
import Mathlib

-- Credit: @MBimrose


universe u v w z

open scoped ENat
open Module

section Cyclic

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]

/-- `R ⧸ (π ^ m)`, the cyclic `R`-module of length `m`. -/
private noncomputable abbrev Q (π : R) (m : ℕ) : Type _ :=
  R ⧸ Ideal.span ({π ^ m} : Set R)

private instance (π : R) (m : ℕ) : Module.Finite R (Q π m) :=
  Module.Finite.quotient R _

lemma Q.finite_of_irreducible {π : R} (hπ : Irreducible π) (m : ℕ) : Finite (Q π m) := by
  unfold Q
  rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]
  rw [IsLocalRing.finite_quotient_iff]
  exact ⟨m, le_rfl⟩

end Cyclic

section Cyclic2

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]

namespace Q2

/-- The `π^s`-torsion submodule of `X`. -/
private def killed (π : R) (s : ℕ) (X : Type*) [AddCommGroup X] [Module R X] : Submodule R X :=
  LinearMap.ker ((LinearMap.lsmul R X) (π ^ s))

@[simp]
lemma mem_killed {π : R} {s : ℕ} {X : Type*} [AddCommGroup X] [Module R X] {x : X} :
    x ∈ killed π s X ↔ π ^ s • x = 0 := Iff.rfl

/-- Multiplication by `π^(max (m-s) 0)` as an `R`-linear map `R → R ⧸ (π^m)`. -/
private noncomputable def f0 (π : R) (s m : ℕ) : R →ₗ[R] Q π m :=
  LinearMap.toSpanSingleton R (Q π m)
    (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ max (m - s) 0))

lemma f0_apply (π : R) (s m : ℕ) (r : R) :
    f0 π s m r = r • (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ max (m - s) 0)) := by
  rfl

lemma ker_f0 {π : R} (hπ : Irreducible π) (s m : ℕ) :
    (f0 π s m).ker = Ideal.span ({π ^ min s m} : Set R) := by
  ext r
  rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
  have hz : f0 π s m r = Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R))
      (r * π ^ max (m - s) 0) := by
    rw [f0_apply, Algebra.smul_def]
    change (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) r) *
      (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ max (m - s) 0)) = _
    rw [← map_mul]
  rw [hz, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  set d := max (m - s) 0 with hd_def
  have hdvd : π ^ m ∣ r * π ^ d ↔ π ^ min s m ∣ r := by
    by_cases h : s ≤ m
    · have hd : d = m - s := by simp [hd_def, Nat.sub_eq_zero_of_le h]
      have hm : m = s + (m - s) := by omega
      have hpow : π ^ m = π ^ s * π ^ (m - s) := by
        conv_lhs => rw [hm, pow_add]
      rw [hd, hpow, mul_dvd_mul_iff_right (pow_ne_zero (m - s) hπ.ne_zero),
        Nat.min_eq_left h]
    · have hm : m ≤ s := by omega
      have hd : d = 0 := by simp [hd_def, Nat.sub_eq_zero_of_le hm]
      rw [hd, pow_zero, mul_one, Nat.min_eq_right hm]
  exact hdvd

lemma range_f0 {π : R} (hπ : Irreducible π) (s m : ℕ) :
    (f0 π s m).range = killed π s (Q π m) := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    rw [mem_killed, f0_apply]
    change π ^ s • (r • (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R))
      (π ^ max (m - s) 0))) = 0
    rw [smul_smul, Algebra.smul_def]
    change (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ s * r)) *
      (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ max (m - s) 0)) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    set d := max (m - s) 0 with hd_def
    by_cases h : s ≤ m
    · have hd : d = m - s := by simp [hd_def, Nat.sub_eq_zero_of_le h]
      have hm : m = s + (m - s) := by omega
      have hpow : π ^ m = π ^ s * π ^ (m - s) := by
        conv_lhs => rw [hm, pow_add]
      rw [hd, hpow]
      exact ⟨r, by ring⟩
    · have hm : m ≤ s := by omega
      have hd : d = 0 := by simp [hd_def, Nat.sub_eq_zero_of_le hm]
      rw [hd, pow_zero, mul_one]
      exact dvd_mul_of_dvd_left (pow_dvd_pow π hm) r
  · intro hx
    rw [mem_killed] at hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span ({π ^ m} : Set R)) x
    have hdiv : π ^ m ∣ π ^ s * a := by
      rw [Algebra.smul_def] at hx
      change (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ s)) *
        (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) a) = 0 at hx
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
      exact hx
    by_cases h : s ≤ m
    · have hm : m = s + (m - s) := by omega
      rw [hm, pow_add] at hdiv
      rw [mul_dvd_mul_iff_left (pow_ne_zero s hπ.ne_zero)] at hdiv
      obtain ⟨r, rfl⟩ := hdiv
      refine ⟨r, ?_⟩
      rw [f0_apply, Algebra.smul_def]
      change (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) r) *
        (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ max (m - s) 0)) =
        Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ (m - s) * r)
      have hd : max (m - s) 0 = m - s := by simp [Nat.sub_eq_zero_of_le h]
      rw [hd, ← map_mul, mul_comm]
    · have hm : m ≤ s := by omega
      refine ⟨a, ?_⟩
      rw [f0_apply, Algebra.smul_def]
      have hd : max (m - s) 0 = 0 := by simp [Nat.sub_eq_zero_of_le hm]
      rw [hd, pow_zero, map_one, mul_one]
      rfl

theorem length_killed_cyclic {π : R} (hπ : Irreducible π) (s m : ℕ) :
    Module.length R (killed π s (Q π m)) = (min s m : ℕ∞) := by
  let f := f0 π s m
  have eker : Q π (min s m) ≃ₗ[R] R ⧸ f.ker :=
    Submodule.quotEquivOfEq (Ideal.span ({π ^ min s m} : Set R) : Submodule R R) f.ker
      (ker_f0 hπ s m).symm
  have erng : (R ⧸ f.ker) ≃ₗ[R] killed π s (Q π m) :=
    (LinearMap.quotKerEquivRange f).trans
      (LinearEquiv.ofEq f.range (killed π s (Q π m)) (range_f0 hπ s m))
  have e : Q π (min s m) ≃ₗ[R] killed π s (Q π m) := eker.trans erng
  rw [← LinearEquiv.length_eq e]
  have hspan : Ideal.span ({π ^ min s m} : Set R) =
      IsLocalRing.maximalIdeal R ^ (min s m) := by
    rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]
  have eQ : Q π (min s m) ≃ₗ[R] R ⧸ IsLocalRing.maximalIdeal R ^ (min s m) :=
    Submodule.quotEquivOfEq _ _ hspan
  rw [LinearEquiv.length_eq eQ, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  by_cases h : s ≤ m
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right (le_of_not_ge h), min_eq_right (by exact_mod_cast le_of_not_ge h)]

end Q2

section Product

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]

namespace Q2

private noncomputable abbrev CyclicProd (π : R) {n : ℕ} (e : Fin n → ℕ) : Type _ :=
  (i : Fin n) → Q π (e i)

private noncomputable def killed_pi_equiv (π : R) (s : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    killed π s (CyclicProd π e) ≃ₗ[R] (i : Fin n) → killed π s (Q π (e i)) where
  toFun x := fun i =>
    ⟨x.1 i, by
      have hx : π ^ s • x.1 = 0 := x.2
      have hxi : π ^ s • x.1 i = 0 := by
        simpa using congrFun hx i
      simpa using hxi⟩
  invFun y :=
    ⟨fun i => (y i).1, by
      have hy : π ^ s • (fun i => (y i).1) = 0 := by
        funext i
        have hi : π ^ s • (y i).1 = 0 := (y i).2
        simpa using hi
      simpa using hy⟩
  map_add' x y := by ext i <;> rfl
  map_smul' c x := by ext i <;> rfl
  left_inv x := by ext i <;> rfl
  right_inv y := by ext i <;> rfl

lemma length_killed_cyclicProd (π : R) (hπ : Irreducible π) (s : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    Module.length R (killed π s (CyclicProd π e)) =
      ∑ i : Fin n, (min s (e i) : ℕ∞) := by
  rw [LinearEquiv.length_eq (killed_pi_equiv π s e)]
  rw [Module.length_pi_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact length_killed_cyclic hπ s (e i)

lemma length_cyclicProd (π : R) (hπ : Irreducible π) {n : ℕ} (e : Fin n → ℕ) :
    Module.length R (CyclicProd π e) = ∑ i : Fin n, (e i : ℕ∞) := by
  rw [Module.length_pi_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hspan : Ideal.span ({π ^ e i} : Set R) =
      IsLocalRing.maximalIdeal R ^ (e i) := by
    rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]
  have eQ : Q π (e i) ≃ₗ[R] R ⧸ IsLocalRing.maximalIdeal R ^ (e i) :=
    Submodule.quotEquivOfEq _ _ hspan
  rw [LinearEquiv.length_eq eQ]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R (e i)

lemma card_Q_base (π : R) (hπ : Irreducible π) (n : ℕ) :
    Nat.card (Q π n) = (Nat.card (Q π 1)) ^ n := by
  classical
  let P : Ideal R := Ideal.span ({π} : Set R)
  have hPprime : P.IsPrime := by
    dsimp only [P]
    rw [← hπ.maximalIdeal_eq]
    exact (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  haveI : Fact P.IsPrime := ⟨hPprime⟩
  have hPne : P ≠ ⊥ := by
    intro h
    have : π ∈ (⊥ : Ideal R) := by
      rw [← h]
      exact Ideal.mem_span_singleton_self π
    exact hπ.ne_zero (Ideal.mem_bot.mp this)
  calc Nat.card (Q π n)
      = Nat.card (R ⧸ P ^ n) := by
        dsimp only [Q, P]
        rw [Ideal.span_singleton_pow]
    _ = Submodule.cardQuot (P ^ n) := (Submodule.cardQuot_apply _).symm
    _ = Submodule.cardQuot P ^ n := cardQuot_pow_of_prime hPne
    _ = Nat.card (R ⧸ P) ^ n := by rw [Submodule.cardQuot_apply]
    _ = Nat.card (Q π 1) ^ n := by
        congr 1
        dsimp only [Q, P]
        simp

lemma card_Q (π : R) (hπ : Irreducible π) (n : ℕ) :
    Nat.card (Q π n) = (Nat.card (IsLocalRing.ResidueField R)) ^ n := by
  have hres : Nat.card (Q π 1) = Nat.card (IsLocalRing.ResidueField R) := by
    have hP : Ideal.span ({π} : Set R) = IsLocalRing.maximalIdeal R := hπ.maximalIdeal_eq.symm
    have hQ : Q π 1 = (R ⧸ (IsLocalRing.maximalIdeal R)) := by
      dsimp only [Q]
      rw [pow_one, hP]
    rw [hQ]
    rfl
  rw [card_Q_base π hπ n, hres]

lemma card_cyclicProd (π : R) (hπ : Irreducible π) {n : ℕ} (e : Fin n → ℕ) :
    Nat.card (CyclicProd π e) =
      (Nat.card (IsLocalRing.ResidueField R)) ^ (∑ i : Fin n, e i) := by
  classical
  haveI hfinQ : ∀ m, Fintype (Q π m) := fun m => by
    haveI := Q.finite_of_irreducible hπ m
    exact Fintype.ofFinite _
  rw [Nat.card_pi]
  have hprod : ∏ i : Fin n, Nat.card (Q π (e i)) =
      ∏ i : Fin n, (Nat.card (IsLocalRing.ResidueField R)) ^ (e i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact card_Q π hπ (e i)
  rw [hprod, ← Finset.prod_pow_eq_pow_sum]


private noncomputable def killedCongr (π : R) (s : ℕ) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : killed π s M ≃ₗ[R] killed π s N where
  toFun x := ⟨e x.1, by
    change π ^ s • e x.1 = 0
    rw [← map_smul]
    have hx : π ^ s • x.1 = 0 := x.2
    rw [hx, map_zero]⟩
  invFun y := ⟨e.symm y.1, by
    change π ^ s • e.symm y.1 = 0
    rw [← map_smul]
    have hy : π ^ s • y.1 = 0 := y.2
    rw [hy, map_zero]⟩
  map_add' x y := by apply Subtype.ext; simp
  map_smul' c x := by apply Subtype.ext; simp
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp

lemma length_killed_congr (π : R) (s : ℕ) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    Module.length R (killed π s M) = Module.length R (killed π s N) :=
  LinearEquiv.length_eq (killedCongr π s e)

private noncomputable def typeEntry (π : R) (s : ℕ) (X : Type*)
    [AddCommGroup X] [Module R X] : ℕ :=
  (Module.length R (killed π s X)).toNat

lemma typeEntry_eq_of_equiv (π : R) (s : ℕ) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : typeEntry π s M = typeEntry π s N := by
  unfold typeEntry
  rw [length_killed_congr π s e]

lemma typeEntry_cyclicProd (π : R) (hπ : Irreducible π) (s : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    typeEntry π s (CyclicProd π e) = ∑ i : Fin n, min s (e i) := by
  unfold typeEntry
  rw [length_killed_cyclicProd π hπ s e]
  rw [ENat.toNat_sum (s := Finset.univ)
    (f := fun i : Fin n => (min s (e i) : ℕ∞))
    (by intro i _; exact ENat.natCast_ne_top (min s (e i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : s ≤ e i
  · rw [min_eq_left (by exact_mod_cast h), min_eq_left h]
    exact ENat.toNat_coe _
  · have he : e i ≤ s := le_of_not_ge h
    rw [min_eq_right (by exact_mod_cast he), min_eq_right he]
    exact ENat.toNat_coe _
end Q2

end Product

namespace LeadUniq

open scoped BigOperators

lemma exists_perm_of_counts {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} (e f : Fin n → α),
      (∀ a, (Finset.univ.filter (fun i => e i = a)).card =
            (Finset.univ.filter (fun i => f i = a)).card) →
      ∃ σ : Equiv.Perm (Fin n), e = f ∘ σ := by
  intro n
  induction n with
  | zero =>
    intro e f _
    refine ⟨Equiv.refl _, ?_⟩
    ext i
    exact i.elim0
  | succ n ih =>
    intro e f h
    let a := e 0
    have hpos : 0 < (Finset.univ.filter (fun i : Fin (n+1) => f i = a)).card := by
      rw [← h a]
      exact Finset.card_pos.mpr ⟨0, by simp [a]⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hfj : f j = a := by simpa using (Finset.mem_filter.mp hj).2
    let sw : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 j
    let f' := f ∘ sw
    have hf'0 : f' 0 = a := by
      simp [f', sw, hfj, a]
    have h' : ∀ b, (Finset.univ.filter (fun i => e i = b)).card =
        (Finset.univ.filter (fun i => f' i = b)).card := by
      intro b
      have hb := h b
      have hcard : (Finset.univ.filter (fun i => f' i = b)).card =
          (Finset.univ.filter (fun i => f i = b)).card := by
        refine Finset.card_bij (fun i _ => sw i) ?_ ?_ ?_
        · intro i hi
          simpa [f', Finset.mem_filter] using (Finset.mem_filter.mp hi).2
        · intro i1 _ i2 _ hh
          exact sw.injective hh
        · intro y hy
          refine ⟨sw.symm y, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hy' : f y = b := by simpa [Finset.mem_filter] using hy
          simpa [f', sw] using hy'
      rw [hcard, ← hb]
    let e' : Fin n → α := fun i => e i.succ
    let f'' : Fin n → α := fun i => f' i.succ
    have htail : ∀ b, (Finset.univ.filter (fun i => e' i = b)).card =
        (Finset.univ.filter (fun i => f'' i = b)).card := by
      intro b
      have hb := h' b
      rw [Fin.card_filter_univ_succ (fun i => e i = b),
          Fin.card_filter_univ_succ (fun i => f' i = b)] at hb
      have hzero : (e 0 = b) ↔ (f' 0 = b) := by rw [hf'0]
      by_cases h0 : e 0 = b
      · have h0' : f' 0 = b := hzero.mp h0
        simp [e', f'', h0, h0'] at hb ⊢
        exact hb
      · have h0' : ¬ f' 0 = b := fun hh => h0 (hzero.mpr hh)
        simp [e', f'', h0, h0'] at hb ⊢
        exact hb
    obtain ⟨τ, hτ⟩ := ih e' f'' htail
    let lift : Equiv.Perm (Fin (n+1)) :=
      (finSuccEquiv n).trans ((Equiv.optionCongr τ).trans (finSuccEquiv n).symm)
    have hlift_zero : lift 0 = 0 := by
      simp [lift, finSuccEquiv_zero]
    have hlift_succ : ∀ i : Fin n, lift i.succ = (τ i).succ := by
      intro i
      simp [lift, finSuccEquiv_succ]
    let σ : Equiv.Perm (Fin (n+1)) := lift.trans sw
    refine ⟨σ, ?_⟩
    funext i
    refine Fin.cases ?_ ?_ i
    · change e 0 = f (sw (lift 0))
      rw [hlift_zero]
      change a = f (sw 0)
      simp [sw, hfj]
    · intro i
      have h := congrFun hτ i
      change e i.succ = f (sw (lift i.succ))
      rw [hlift_succ]
      exact h

lemma sum_ite_le_min (s a : ℕ) :
    (∑ r ∈ Finset.range s, (if r + 1 ≤ a then 1 else 0)) = min s a := by
  rw [Finset.sum_boole (R := ℕ)]
  have hf : (Finset.range s).filter (fun r => r + 1 ≤ a) = Finset.range (min s a) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]
  simp

lemma tail_eq_of_sum_min_eq {n : ℕ} (e f : Fin n → ℕ)
    (h : ∀ s, (∑ i, min s (e i)) = (∑ i, min s (f i))) :
    ∀ s, (Finset.univ.filter (fun i : Fin n => s ≤ e i)).card =
      (Finset.univ.filter (fun i : Fin n => s ≤ f i)).card := by
  let T : ℕ → ℕ := fun r => (Finset.univ.filter (fun i : Fin n => r+1 ≤ e i)).card
  let U : ℕ → ℕ := fun r => (Finset.univ.filter (fun i : Fin n => r+1 ≤ f i)).card
  have hsum : ∀ s, (∑ i, min s (e i)) = (∑ r ∈ Finset.range s, T r) := by
    intro s
    have hper : ∀ i : Fin n, min s (e i) =
        ∑ r ∈ Finset.range s, (if r+1 ≤ e i then 1 else 0) := by
      intro i
      rw [sum_ite_le_min]
    calc
      (∑ i, min s (e i)) = ∑ i, ∑ r ∈ Finset.range s, (if r+1 ≤ e i then 1 else 0) := by
        apply Finset.sum_congr rfl; intro i _; exact hper i
      _ = ∑ r ∈ Finset.range s, ∑ i, (if r+1 ≤ e i then 1 else 0) := by
        rw [Finset.sum_comm]
      _ = ∑ r ∈ Finset.range s, T r := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_boole (R := ℕ)]
        rfl
  have hsumf : ∀ s, (∑ i, min s (f i)) = (∑ r ∈ Finset.range s, U r) := by
    intro s
    have hper : ∀ i : Fin n, min s (f i) =
        ∑ r ∈ Finset.range s, (if r+1 ≤ f i then 1 else 0) := by
      intro i
      rw [sum_ite_le_min]
    calc
      (∑ i, min s (f i)) = ∑ i, ∑ r ∈ Finset.range s, (if r+1 ≤ f i then 1 else 0) := by
        apply Finset.sum_congr rfl; intro i _; exact hper i
      _ = ∑ r ∈ Finset.range s, ∑ i, (if r+1 ≤ f i then 1 else 0) := by
        rw [Finset.sum_comm]
      _ = ∑ r ∈ Finset.range s, U r := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_boole (R := ℕ)]
        rfl
  have hpref : ∀ s, (∑ r ∈ Finset.range s, T r) = (∑ r ∈ Finset.range s, U r) := by
    intro s
    rw [← hsum s, ← hsumf s]
    exact h s
  have hTU : ∀ r, T r = U r := by
    intro r
    have h1 := hpref (r+1)
    have h0 := hpref r
    rw [Finset.sum_range_succ (f := T) (n := r)] at h1
    rw [Finset.sum_range_succ (f := U) (n := r)] at h1
    omega
  intro s
  cases s with
  | zero => simp
  | succ s => exact hTU s

lemma counts_eq_of_sum_min_eq {n : ℕ} (e f : Fin n → ℕ)
    (h : ∀ s, (∑ i, min s (e i)) = (∑ i, min s (f i))) (a : ℕ) :
    (Finset.univ.filter (fun i : Fin n => e i = a)).card =
      (Finset.univ.filter (fun i : Fin n => f i = a)).card := by
  have htail := tail_eq_of_sum_min_eq e f h
  have hdiff : ∀ (g : Fin n → ℕ),
      (Finset.univ.filter (fun i : Fin n => g i = a)).card =
        (Finset.univ.filter (fun i : Fin n => a ≤ g i)).card -
          (Finset.univ.filter (fun i : Fin n => a + 1 ≤ g i)).card := by
    intro g
    have hsub : (Finset.univ.filter (fun i : Fin n => a + 1 ≤ g i)) ⊆
        (Finset.univ.filter (fun i : Fin n => a ≤ g i)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    have hset : (Finset.univ.filter (fun i : Fin n => g i = a)) =
        (Finset.univ.filter (fun i : Fin n => a ≤ g i)) \ (Finset.univ.filter (fun i : Fin n => a + 1 ≤ g i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      omega
    rw [hset, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  rw [hdiff e, hdiff f, htail a, htail (a+1)]

lemma exists_perm_of_sum_min_eq {n : ℕ} (e f : Fin n → ℕ)
    (h : ∀ s, (∑ i, min s (e i)) = (∑ i, min s (f i))) :
    ∃ σ : Equiv.Perm (Fin n), e = f ∘ σ :=
  exists_perm_of_counts e f (counts_eq_of_sum_min_eq e f h)

lemma exists_pi_linearEquiv_of_sum_min_eq
    {R : Type*} [Semiring R] {φ : ℕ → Type*}
    [∀ a, AddCommMonoid (φ a)] [∀ a, Module R (φ a)]
    {n : ℕ} (e f : Fin n → ℕ)
    (h : ∀ s, (∑ i, min s (e i)) = (∑ i, min s (f i))) :
    Nonempty (((i : Fin n) → φ (e i)) ≃ₗ[R] ((i : Fin n) → φ (f i))) := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_sum_min_eq e f h
  refine ⟨?_⟩
  have hσ' : ∀ i : Fin n, e i = f (σ i) := congrFun hσ
  have hcast : ∀ i : Fin n, φ (e i) ≃ₗ[R] φ (f (σ i)) :=
    fun i => LinearEquiv.cast (R := R) (M := φ) (hσ' i)
  exact (LinearEquiv.piCongrRight hcast).trans
    (LinearEquiv.piCongrLeft R (fun i : Fin n => φ (f i)) σ)

end LeadUniq

/-!
# H3 Part A: pair-count reduction and torsor cardinality

This file formalizes Part A of the H3 reduction:

1. `hasPiPartner_iff`: for a finite `R`-module `M` over a DVR `R` with
   uniformizer `π`, an endomorphism `X` has a `π`-inverse `Y`
   (`X * Y = Y * X = π • 1`) iff
   `ker X ≤ torsionBy R M π` and `∀ m, π • m ∈ range X`.
2. For fixed `X` satisfying this condition, the set of solutions `Y` is in
   bijection with `Hom_R (M ⧸ range X) (ker X)`; when `M` is a finite
   module (so of finite length), the two elementary modules `ker X` and
   `M ⧸ range X` have equal residue-field dimension `ℓ`, and the number
   of solutions is `q ^ (ℓ * ℓ)` where `q = |R ⧸ (π)|`.
3. The set of endomorphisms `X` with prescribed kernel `K` and range `I`
   is in bijection with `(M ⧸ K) ≃ₗ[R] I`, hence, if `M ⧸ K ≃ I`, its
   cardinality is `|I ≃ₗ[R] I|`.
-/

open scoped Pointwise

namespace H3Pair

section Basic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `X` admits a `π`-inverse on `M`. -/
private def HasPiPartner (π : R) (X : Module.End R M) : Prop :=
  ∃ Y : Module.End R M, X * Y = π • (1 : Module.End R M) ∧
    Y * X = π • (1 : Module.End R M)

/-- The two necessary and sufficient conditions of Lemma 1. -/
private def PiInverseCondition (π : R) (X : Module.End R M) : Prop :=
  LinearMap.ker X ≤ Submodule.torsionBy R M π ∧
    ∀ m : M, π • m ∈ LinearMap.range X

/-- Forward direction of Lemma 1. -/
theorem piInverseCondition_of_hasPiPartner {π : R} {X : Module.End R M}
    (h : HasPiPartner π X) : PiInverseCondition π X := by
  rcases h with ⟨Y, hXY, hYX⟩
  constructor
  · intro x hx
    rw [Submodule.mem_torsionBy_iff]
    have h1 : (π • (1 : Module.End R M)) x = π • x := by
      simp [LinearMap.smul_apply]
    have h2 : (Y * X) x = 0 := by
      rw [Module.End.mul_apply, hx, map_zero]
    rw [← h1, ← hYX, Module.End.mul_apply, hx, map_zero]
  · intro m
    refine ⟨Y m, ?_⟩
    have h1 : (π • (1 : Module.End R M)) m = π • m := by
      simp [LinearMap.smul_apply]
    rw [← h1, ← hXY, Module.End.mul_apply]

variable (π : R) (X : Module.End R M)

/-- The map `s : range X → M` sending `X m` to `π m`, defined under the
first half of the condition `ker X ≤ M[π]`. -/
private noncomputable def piSection (hX : PiInverseCondition π X) :
    LinearMap.range X →ₗ[R] M :=
  let hker : LinearMap.ker X ≤ LinearMap.ker (π • (1 : Module.End R M)) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.smul_apply, Module.End.one_apply]
    exact (Submodule.mem_torsionBy_iff π x).mp (hX.1 hx)
  ((LinearMap.ker X).liftQ (π • (1 : Module.End R M)) hker).comp
    ((LinearMap.quotKerEquivRange X).symm : (LinearMap.range X) →ₗ[R] (M ⧸ LinearMap.ker X))

@[simp] theorem piSection_apply_image (hX : PiInverseCondition π X) (m : M) :
    piSection π X hX ⟨X m, LinearMap.mem_range_self X m⟩ = π • m := by
  simp [piSection]

/-- Applying a `π`-inverse equation pointwise. -/
theorem apply_of_mul_eq_smul_one {π : R} {A B : Module.End R M}
    (h : A * B = π • (1 : Module.End R M)) (m : M) : A (B m) = π • m := by
  have := congrArg (fun f : Module.End R M => f m) h
  simpa [Module.End.mul_apply, LinearMap.smul_apply] using this

end Basic

section Converse

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- `R ⧸ (π ^ n)`, matching `OMA.H3Aut.DVRQuot`. -/
private abbrev DVRQuot (π : R) (m : ℕ) : Type _ :=
  R ⧸ Ideal.span ({π ^ m} : Set R)

/-- Converse direction of Lemma 1 (existence of a `π`-inverse). -/
theorem hasPiPartner_of_piInverseCondition {π : R} (hπ : Irreducible π)
    {X : Module.End R M} (hX : PiInverseCondition π X) :
    HasPiPartner π X := by
  classical
  have hmax : (Ideal.span {π}).IsMaximal := by
    rw [← hπ.maximalIdeal_eq]
    infer_instance
  let k := R ⧸ Ideal.span {π}
  letI : (Ideal.span {π}).IsMaximal := hmax
  letI : Field k := Ideal.Quotient.field (Ideal.span {π})
  let I : Submodule R M := LinearMap.range X
  let C := M ⧸ I
  have hC : Module.IsTorsionBy R C π := (Module.isTorsionBy_quotient_iff I π).mpr hX.2
  letI : Module k C := hC.module (R := R)
  haveI : Module.Finite R C := inferInstance
  haveI : Module.Finite k C := Module.Finite.of_restrictScalars_finite R k C
  let n := Module.finrank k C
  let b : Module.Basis (Fin n) k C := Module.finBasis k C
  let q : M →ₗ[R] C := I.mkQ
  have hq_mk (m : M) : q m = Submodule.Quotient.mk (p := I) m := rfl
  have hq_surj : Function.Surjective q := Submodule.mkQ_surjective I
  -- Lift the basis vectors of `C` to `M`.
  let mj : Fin n → M := fun j =>
    Classical.choose (Submodule.Quotient.mk_surjective (p := I) (b j))
  have hmj (j : Fin n) : q (mj j) = b j := by
    exact Classical.choose_spec (Submodule.Quotient.mk_surjective (p := I) (b j))
  -- Choose `y j` with `X (y j) = π • mj j`.
  let yj : Fin n → M := fun j =>
    Classical.choose (hX.2 (mj j))
  have hyj (j : Fin n) : X (yj j) = π • mj j :=
    Classical.choose_spec (hX.2 (mj j))
  -- The linear map `φ : (Fin n → R) → M` picking a lift of the basis.
  let φ : (Fin n → R) →ₗ[R] M :=
    { toFun := fun f => ∑ j, f j • mj j
      map_add' := by
        intro f g
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r f
        simp [Finset.smul_sum, smul_smul] }
  -- The linear map `η : (Fin n → R) → M` sending coefficients to `∑ f j • yj j`.
  let η : (Fin n → R) →ₗ[R] M :=
    { toFun := fun f => ∑ j, f j • yj j
      map_add' := by
        intro f g
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r f
        simp [Finset.smul_sum, smul_smul] }
  let s : I →ₗ[R] M := piSection π X hX
  let Y0 : I × (Fin n → R) →ₗ[R] M :=
    { toFun := fun p => s p.1 + η p.2
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel
      map_smul' := by
        intro r p
        change s (r • p.1) + η (r • p.2) = r • (s p.1 + η p.2)
        rw [map_smul, map_smul, smul_add] }
  let Φ : I × (Fin n → R) →ₗ[R] M :=
    { toFun := fun p => p.1.val + φ p.2
      map_add' := by
        intro p q
        change (p.1 + q.1).val + φ (p.2 + q.2) =
          (p.1.val + φ p.2) + (q.1.val + φ q.2)
        rw [Submodule.coe_add, map_add]
        abel
      map_smul' := by
        intro r p
        change (r • p.1).val + φ (r • p.2) = r • (p.1.val + φ p.2)
        rw [SetLike.val_smul, map_smul, smul_add] }
  -- Key quotient compatibility of `φ`.
  have hφmod (f : Fin n → R) :
      q (φ f) = ∑ j, (Ideal.Quotient.mk (Ideal.span {π}) (f j)) • b j := by
    change q (∑ j, f j • mj j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hmj j]
    rfl
  -- Surjectivity of `Φ`.
  have hΦsurj : Function.Surjective Φ := by
    intro m
    let c : C := q m
    let r : Fin n → R := fun j =>
      Classical.choose (Ideal.Quotient.mk_surjective (I := Ideal.span {π}) (b.repr c j))
    have hr (j : Fin n) :
        Ideal.Quotient.mk (Ideal.span {π}) (r j) = b.repr c j :=
      Classical.choose_spec (Ideal.Quotient.mk_surjective (I := Ideal.span {π}) (b.repr c j))
    have hqφ : q (φ r) = c := by
      rw [hφmod r]
      conv_rhs => rw [← b.sum_repr c]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hr j]
    have hmem : m - φ r ∈ I := by
      rw [← Submodule.Quotient.mk_eq_zero I]
      change q (m - φ r) = 0
      rw [map_sub, hqφ]
      exact sub_self c
    let i : I := ⟨m - φ r, hmem⟩
    refine ⟨(i, r), ?_⟩
    change (m - φ r) + φ r = m
    abel
  have hrange_top : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hΦsurj
  -- Kernel inclusion `ker Φ ≤ ker Y0`.
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Y0 := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    let f : Fin n → R := p.2
    have hpval : p.1.val + φ f = 0 := hp
    have hp1 : p.1.val = - φ f := eq_neg_of_add_eq_zero_left hpval
    have hp1q : q p.1.val = 0 := by
      change Submodule.Quotient.mk (p := I) p.1.val = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact p.1.2
    have hqφ0 : q (φ f) = 0 := by
      have hneg : φ f = -p.1.val := by rw [hp1, neg_neg]
      rw [hneg, map_neg, hp1q, neg_zero]
    have hsum0 : ∑ j, (Ideal.Quotient.mk (Ideal.span {π}) (f j)) • b j = 0 := by
      rw [← hφmod f]
      exact hqφ0
    have hc0 : ∀ j, Ideal.Quotient.mk (Ideal.span {π}) (f j) = 0 := by
      intro j
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent)
        (fun i => Ideal.Quotient.mk (Ideal.span {π}) (f i)) hsum0 j
    have ht : ∀ j, ∃ t : R, f j = π * t := by
      intro j
      have hmem : f j ∈ Ideal.span {π} :=
        (Ideal.Quotient.eq_zero_iff_mem).mp (hc0 j)
      exact Ideal.mem_span_singleton.mp hmem
    let t : Fin n → R := fun j => Classical.choose (ht j)
    have ht' (j : Fin n) : f j = π * t j := Classical.choose_spec (ht j)
    have hp1_sub : p.1 = - ∑ j, t j • (⟨X (yj j), LinearMap.mem_range_self X (yj j)⟩ : I) := by
      apply Subtype.ext
      rw [hp1]
      simp only [Submodule.coe_neg, Submodule.coe_sum, Submodule.coe_smul]
      change -(∑ j, f j • mj j) = -(∑ j, t j • X (yj j))
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [ht' j]
      conv_rhs => rw [hyj j]
      rw [smul_smul, mul_comm (t j) π]
    have hpiSec : s p.1 = -η f := by
      rw [hp1_sub]
      rw [map_neg, map_sum]
      congr 1
      have hη : η f = ∑ j, f j • yj j := rfl
      rw [hη]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      have hs : s ⟨X (yj j), LinearMap.mem_range_self X (yj j)⟩ = π • yj j := by
        exact piSection_apply_image π X hX (yj j)
      rw [hs, smul_smul, mul_comm (t j) π, ← ht' j]
    have hY0p : Y0 p = 0 := by
      have hY0 : Y0 p = s p.1 + η p.2 := rfl
      rw [hY0, hpiSec]
      change -η f + η f = 0
      rw [neg_add_cancel]
    exact hY0p
  -- Factor `Y0` through the quotient `Φ` and push forward along the isomorphism.
  let Ψ : ((I × (Fin n → R)) ⧸ LinearMap.ker Φ) ≃ₗ[R] M :=
    (LinearMap.quotKerEquivRange Φ).trans
      (LinearEquiv.ofTop (LinearMap.range Φ) hrange_top)
  let Ybar : ((I × (Fin n → R)) ⧸ LinearMap.ker Φ) →ₗ[R] M :=
    (LinearMap.ker Φ).liftQ Y0 hker
  let Y : Module.End R M :=
    Ybar.comp (Ψ.symm : M →ₗ[R] ((I × (Fin n → R)) ⧸ LinearMap.ker Φ))
  have hΨmk (p : I × (Fin n → R)) :
      Ψ (Submodule.Quotient.mk (p := LinearMap.ker Φ) p) = Φ p := by
    simp [Ψ, LinearMap.quotKerEquivRange, LinearEquiv.ofTop]
  have hYΦ (p : I × (Fin n → R)) : Y (Φ p) = Y0 p := by
    change Ybar (Ψ.symm (Φ p)) = Y0 p
    rw [← hΨmk p, LinearEquiv.symm_apply_apply]
    rfl
  -- Auxiliary computation on `I`.
  have hX_piSec (i : I) : X (s i) = π • i.val := by
    obtain ⟨z, hz⟩ := i.2
    have hsub : s i = π • z := by
      rw [show i = ⟨X z, LinearMap.mem_range_self X z⟩ from Subtype.ext hz.symm]
      exact piSection_apply_image π X hX z
    rw [hsub, map_smul, hz]
  have hX_eta (f : Fin n → R) : X (η f) = π • φ f := by
    change X (∑ j, f j • yj j) = π • (∑ j, f j • mj j)
    calc X (∑ j, f j • yj j)
        = ∑ j, X (f j • yj j) := by rw [map_sum]
      _ = ∑ j, f j • X (yj j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [map_smul]
      _ = ∑ j, π • (f j • mj j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hyj j, smul_smul, smul_smul, mul_comm (f j) π]
      _ = π • (∑ j, f j • mj j) := by
          rw [Finset.smul_sum]
  have hXY0 (p : I × (Fin n → R)) : X (Y0 p) = π • Φ p := by
    change X (s p.1 + η p.2) = π • (p.1.val + φ p.2)
    rw [map_add, hX_piSec, hX_eta, smul_add]
  have hXY : X * Y = π • (1 : Module.End R M) := by
    ext m
    obtain ⟨p, rfl⟩ := hΦsurj m
    rw [Module.End.mul_apply, hYΦ, hXY0, LinearMap.smul_apply, Module.End.one_apply]
  have hYX : Y * X = π • (1 : Module.End R M) := by
    ext m
    let p : I × (Fin n → R) := (⟨X m, LinearMap.mem_range_self X m⟩, 0)
    have hΦp : Φ p = X m := by
      change (⟨X m, LinearMap.mem_range_self X m⟩ : I).val + φ 0 = X m
      have hφ0 : φ 0 = 0 := map_zero φ
      rw [hφ0, add_zero]
    have hY0p : Y0 p = π • m := by
      change s ⟨X m, LinearMap.mem_range_self X m⟩ + η 0 = π • m
      rw [map_zero η, add_zero, show s ⟨X m, LinearMap.mem_range_self X m⟩ = π • m from
        piSection_apply_image π X hX m]
    rw [Module.End.mul_apply]
    have hYp : Y (X m) = Y0 p := by
      rw [← hΦp, hYΦ]
    rw [hYp, hY0p, LinearMap.smul_apply, Module.End.one_apply]
  exact ⟨Y, hXY, hYX⟩


section Solutions

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The set of `π`-inverse partners of `X`. -/
private abbrev PiSolutions (π : R) (X : Module.End R M) :=
  { Y : Module.End R M // X * Y = π • (1 : Module.End R M) ∧
      Y * X = π • (1 : Module.End R M) }

/-- Given a base solution `Y0`, every solution `Y` differs from `Y0` by an
`R`-linear map `M ⧸ range X → ker X`. -/
private noncomputable def solutionEquivHomOfPartner (π : R) (X Y0 : Module.End R M)
    (hXY0 : X * Y0 = π • (1 : Module.End R M))
    (hYX0 : Y0 * X = π • (1 : Module.End R M)) :
    PiSolutions π X ≃ ((M ⧸ LinearMap.range X) →ₗ[R] LinearMap.ker X) := by
  classical
  let toFun : PiSolutions π X → ((M ⧸ LinearMap.range X) →ₗ[R] LinearMap.ker X) :=
    fun Y =>
      let D : Module.End R M := Y.1 - Y0
      let Dk : M →ₗ[R] LinearMap.ker X :=
        LinearMap.codRestrict (LinearMap.ker X) D (by
          intro m
          rw [LinearMap.mem_ker]
          change X (Y.1 m - Y0 m) = 0
          rw [map_sub, apply_of_mul_eq_smul_one Y.2.1 m,
            apply_of_mul_eq_smul_one hXY0 m, sub_self])
      (LinearMap.range X).liftQ Dk (by
        intro x hx
        rw [LinearMap.mem_ker]
        obtain ⟨m, rfl⟩ := hx
        apply Subtype.ext
        change Y.1 (X m) - Y0 (X m) = 0
        rw [apply_of_mul_eq_smul_one Y.2.2 m,
          apply_of_mul_eq_smul_one hYX0 m, sub_self])
  let invFun : ((M ⧸ LinearMap.range X) →ₗ[R] LinearMap.ker X) → PiSolutions π X :=
    fun g =>
      let Dg : Module.End R M :=
        (LinearMap.ker X).subtype.comp (g.comp (LinearMap.range X).mkQ)
      have hXDg : X.comp Dg = 0 := by
        ext m
        change X (Dg m) = 0
        exact (g ((LinearMap.range X).mkQ m)).2
      have hDgX : Dg.comp X = 0 := by
        ext m
        change (g ((LinearMap.range X).mkQ (X m))).val = 0
        have hz : (LinearMap.range X).mkQ (X m) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨m, rfl⟩
        simp [hz]
      ⟨Y0 + Dg, by
        ext m
        change X (Y0 m + Dg m) = π • m
        have h2 : X (Dg m) = 0 := by
          have := congrArg (fun f : Module.End R M => f m) hXDg
          simpa [LinearMap.comp_apply] using this
        rw [map_add, apply_of_mul_eq_smul_one hXY0 m, h2, add_zero],
      by
        ext m
        change Y0 (X m) + Dg (X m) = π • m
        have h2 : Dg (X m) = 0 := by
          have := congrArg (fun f : Module.End R M => f m) hDgX
          simpa [LinearMap.comp_apply] using this
        rw [apply_of_mul_eq_smul_one hYX0 m, h2, add_zero]⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := ?_
      right_inv := ?_ }
  · intro Y
    apply Subtype.ext
    ext m
    change Y0 m + (toFun Y ((LinearMap.range X).mkQ m)).val = Y.1 m
    have hval : (toFun Y ((LinearMap.range X).mkQ m)).val =
        Y.1 m - Y0 m := by
      dsimp only [toFun]
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
      rfl
    rw [hval]
    abel
  · intro g
    apply LinearMap.ext
    intro c
    refine Submodule.Quotient.induction_on (LinearMap.range X) c (fun m => ?_)
    apply Subtype.ext
    change (toFun (invFun g) ((LinearMap.range X).mkQ m)).val = (g ((LinearMap.range X).mkQ m)).val
    dsimp only [toFun, invFun]
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
    simp

/-- The torsor equivalence for the solution set of a `π`-inverse. -/
private noncomputable def solutionEquivHom (π : R) (X : Module.End R M)
    (h : HasPiPartner π X) :
    PiSolutions π X ≃ ((M ⧸ LinearMap.range X) →ₗ[R] LinearMap.ker X) :=
  solutionEquivHomOfPartner π X (Classical.choose h) (Classical.choose_spec h).1
    (Classical.choose_spec h).2

end Solutions

/-- Lemma 1: existence of a `π`-inverse partner is equivalent to the two
submodule conditions. -/
theorem hasPiPartner_iff {π : R} (hπ : Irreducible π) {X : Module.End R M} :
    HasPiPartner π X ↔ PiInverseCondition π X :=
  ⟨piInverseCondition_of_hasPiPartner, hasPiPartner_of_piInverseCondition hπ⟩

end Converse

section PairCard

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Residue-field dimension of a module annihilated by a uniformizer `π`. -/
private noncomputable def torsionFinrank (π : R) (hπ : Irreducible π) (N : Type*)
    [AddCommGroup N] [Module R N] (hN : Module.IsTorsionBy R N π) : ℕ :=
  let : (Ideal.span {π}).IsMaximal := by
    rw [← hπ.maximalIdeal_eq]
    infer_instance
  let : Field (R ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let : Module (R ⧸ Ideal.span {π}) N := hN.module (R := R)
  Module.finrank (R ⧸ Ideal.span {π}) N

lemma isTorsionBy_ker_range {π : R} {X : Module.End R M}
    (hX : PiInverseCondition π X) :
    Module.IsTorsionBy R (LinearMap.ker X) π := by
  intro x
  apply Subtype.ext
  exact (Submodule.mem_torsionBy_iff π (x : M)).mp (hX.1 x.2)

lemma isTorsionBy_quotient_range {π : R} {X : Module.End R M}
    (hX : PiInverseCondition π X) :
    Module.IsTorsionBy R (M ⧸ LinearMap.range X) π := by
  rw [Module.isTorsionBy_quotient_iff]
  exact hX.2

/-- `R`-linear maps between two modules killed by `π` are the same as linear
maps over the residue field `R ⧸ (π)`. -/
private noncomputable def homEquivHomQuotient {R N₁ N₂ : Type*} [CommRing R]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (I : Ideal R) [Module (R ⧸ I) N₁] [Module (R ⧸ I) N₂]
    (h₁ : ∀ (b : R) (x : N₁), (Ideal.Quotient.mk I b) • x = b • x)
    (h₂ : ∀ (b : R) (x : N₂), (Ideal.Quotient.mk I b) • x = b • x) :
    (N₁ →ₗ[R] N₂) ≃ (N₁ →ₗ[R ⧸ I] N₂) := by
  let toK : (N₁ →ₗ[R] N₂) → (N₁ →ₗ[R ⧸ I] N₂) := fun f =>
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [h₁ b x, f.map_smul]
        change b • f x = (Ideal.Quotient.mk I b) • f x
        rw [h₂ b (f x)] }
  let toR : (N₁ →ₗ[R ⧸ I] N₂) → (N₁ →ₗ[R] N₂) := fun g =>
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r x => by
        rw [← h₁ r x, g.map_smul, h₂ r (g x)]
        simp only [RingHom.id_apply] }
  exact
    { toFun := toK
      invFun := toR
      left_inv := fun f => by ext x; rfl
      right_inv := fun g => by ext x; rfl }

/-- Cardinality of linear maps between finite-dimensional vector spaces over a
finite field. -/
lemma card_linearMap_finField {F U V : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V] :
    Nat.card (U →ₗ[F] V) =
      Nat.card F ^ (Module.finrank F U * Module.finrank F V) := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := U →ₗ[F] V)]
  congr 1
  exact Module.finrank_linearMap F F U V

/-- Number of `π`-inverse partners, in terms of the residue-field dimensions of
`M ⧸ range X` and `ker X`. -/
theorem card_solutions_of_piInverseCondition {π : R} (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] {X : Module.End R M}
    (hX : PiInverseCondition π X) :
    Nat.card (PiSolutions π X) =
      (Nat.card (DVRQuot π 1)) ^
        (torsionFinrank π hπ (M ⧸ LinearMap.range X)
            (isTorsionBy_quotient_range hX) *
          torsionFinrank π hπ (LinearMap.ker X)
            (isTorsionBy_ker_range hX)) := by
  classical
  let k := R ⧸ Ideal.span {π}
  have hD : DVRQuot π 1 = k := by
    dsimp only [DVRQuot, k]
    simp
  haveI : Finite k := by
    rw [← hD]
    infer_instance
  letI : Fintype k := Fintype.ofFinite k
  have hmax : (Ideal.span {π}).IsMaximal := by
    rw [← hπ.maximalIdeal_eq]
    infer_instance
  letI : Field k := Ideal.Quotient.field (Ideal.span {π})
  have hK := isTorsionBy_ker_range hX
  have hC := isTorsionBy_quotient_range hX
  letI : Module k (LinearMap.ker X) := hK.module (R := R)
  letI : Module k (M ⧸ LinearMap.range X) := hC.module (R := R)
  have hfinK : Module.Finite R (LinearMap.ker X) := inferInstance
  have hfinC : Module.Finite R (M ⧸ LinearMap.range X) := inferInstance
  letI : Module.Finite k (LinearMap.ker X) :=
    Module.Finite.of_restrictScalars_finite R k (LinearMap.ker X)
  letI : Module.Finite k (M ⧸ LinearMap.range X) :=
    Module.Finite.of_restrictScalars_finite R k (M ⧸ LinearMap.range X)
  have h1 : Nat.card (PiSolutions π X) =
      Nat.card ((M ⧸ LinearMap.range X) →ₗ[R] LinearMap.ker X) :=
    Nat.card_congr (solutionEquivHom π X (hasPiPartner_of_piInverseCondition hπ hX))
  have h2 : Nat.card ((M ⧸ LinearMap.range X) →ₗ[R] LinearMap.ker X) =
      Nat.card ((M ⧸ LinearMap.range X) →ₗ[k] LinearMap.ker X) :=
    Nat.card_congr (homEquivHomQuotient (Ideal.span {π})
      (fun b x => hC.mk_smul b x)
      (fun b x => hK.mk_smul b x))
  have h3 : Nat.card ((M ⧸ LinearMap.range X) →ₗ[k] LinearMap.ker X) =
      Nat.card k ^ (Module.finrank k (M ⧸ LinearMap.range X) *
        Module.finrank k (LinearMap.ker X)) :=
    card_linearMap_finField
  rw [h1, h2, h3]
  have hk : Nat.card k = Nat.card (DVRQuot π 1) := by rw [hD]
  have hfC : torsionFinrank π hπ (M ⧸ LinearMap.range X)
        (isTorsionBy_quotient_range hX) =
      Module.finrank k (M ⧸ LinearMap.range X) := by
    dsimp only [torsionFinrank]
  have hfK : torsionFinrank π hπ (LinearMap.ker X)
        (isTorsionBy_ker_range hX) =
      Module.finrank k (LinearMap.ker X) := by
    dsimp only [torsionFinrank]
  rw [hk, hfC, hfK]

/-- Number of `π`-inverse partners when `ker X` and `M ⧸ range X` have the same
residue-field dimension `ℓ`: it is `q ^ (ℓ * ℓ)`. -/
theorem card_solutions {π : R} (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] {X : Module.End R M}
    (hX : PiInverseCondition π X)
    (hℓ : torsionFinrank π hπ (LinearMap.ker X) (isTorsionBy_ker_range hX) =
      torsionFinrank π hπ (M ⧸ LinearMap.range X)
        (isTorsionBy_quotient_range hX)) :
    Nat.card (PiSolutions π X) =
      (Nat.card (DVRQuot π 1)) ^
        (torsionFinrank π hπ (LinearMap.ker X) (isTorsionBy_ker_range hX) *
         torsionFinrank π hπ (LinearMap.ker X) (isTorsionBy_ker_range hX)) := by
  rw [card_solutions_of_piInverseCondition hπ hX, ← hℓ, mul_comm]

/-- For a finite (as a type) `R`-module `M` and `X` satisfying the
`π`-inverse condition, `ker X` and `M ⧸ range X` have the same
residue-field dimension. -/
theorem torsionFinrank_ker_eq_quotient {π : R} (hπ : Irreducible π) [Finite M]
    {X : Module.End R M} (hX : PiInverseCondition π X) :
    torsionFinrank π hπ (LinearMap.ker X) (isTorsionBy_ker_range hX) =
      torsionFinrank π hπ (M ⧸ LinearMap.range X)
        (isTorsionBy_quotient_range hX) := by
  classical
  let k := R ⧸ Ideal.span {π}
  have hmax : (Ideal.span {π}).IsMaximal := by
    rw [← hπ.maximalIdeal_eq]
    infer_instance
  letI : Field k := Ideal.Quotient.field (Ideal.span {π})
  have hK := isTorsionBy_ker_range hX
  have hC := isTorsionBy_quotient_range hX
  letI hKm : Module k (LinearMap.ker X) := hK.module (R := R)
  letI hCm : Module k (M ⧸ LinearMap.range X) := hC.module (R := R)
  have hfinK : Module.Finite k (LinearMap.ker X) :=
    Module.Finite.of_restrictScalars_finite R k (LinearMap.ker X)
  have hfinC : Module.Finite k (M ⧸ LinearMap.range X) :=
    Module.Finite.of_restrictScalars_finite R k (M ⧸ LinearMap.range X)
  have hsurj : Function.Surjective (algebraMap R k) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective
  have hlenK : Module.length R (LinearMap.ker X) =
      Module.length k (LinearMap.ker X) :=
    Module.length_eq_of_surjective (R := k) (S := R) hsurj
  have hlenC : Module.length R (M ⧸ LinearMap.range X) =
      Module.length k (M ⧸ LinearMap.range X) :=
    Module.length_eq_of_surjective (R := k) (S := R) hsurj
  have hsurj_range : Function.Surjective X.rangeRestrict := by
    rintro ⟨y, m, rfl⟩
    exact ⟨m, rfl⟩
  have hlen1 : Module.length R M =
      Module.length R (LinearMap.ker X) +
        Module.length R (LinearMap.range X) := by
    refine Module.length_eq_add_of_exact (LinearMap.ker X).subtype X.rangeRestrict
      (Submodule.subtype_injective _) hsurj_range ?_
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  have hlen2 : Module.length R M =
      Module.length R (LinearMap.range X) +
        Module.length R (M ⧸ LinearMap.range X) :=
    Module.length_eq_add_of_exact (LinearMap.range X).subtype (LinearMap.range X).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _)
  have hfin_range : Module.length R (LinearMap.range X) ≠ ⊤ :=
    Module.length_ne_top
  have hlen_eq : Module.length R (LinearMap.ker X) =
      Module.length R (M ⧸ LinearMap.range X) := by
    have h := hlen1.symm.trans hlen2
    have h' : Module.length R (LinearMap.range X) +
          Module.length R (LinearMap.ker X) =
        Module.length R (LinearMap.range X) +
          Module.length R (M ⧸ LinearMap.range X) := by
      rw [add_comm (Module.length R (LinearMap.range X))
            (Module.length R (LinearMap.ker X))]
      exact h
    exact WithTop.add_left_cancel hfin_range h'
  have hlenKk : Module.length k (LinearMap.ker X) =
      (Module.finrank k (LinearMap.ker X) : ℕ∞) :=
    Module.length_eq_finrank k (LinearMap.ker X)
  have hlenCk : Module.length k (M ⧸ LinearMap.range X) =
      (Module.finrank k (M ⧸ LinearMap.range X) : ℕ∞) :=
    Module.length_eq_finrank k (M ⧸ LinearMap.range X)
  have hfinrank_eq : Module.finrank k (LinearMap.ker X) =
      Module.finrank k (M ⧸ LinearMap.range X) := by
    have h := hlenK.symm.trans (hlen_eq.trans hlenC)
    rw [hlenKk, hlenCk] at h
    exact WithTop.coe_eq_coe.mp h
  dsimp only [torsionFinrank]
  exact hfinrank_eq

/-- Number of `π`-inverse partners for a finite module: `q ^ (ℓ * ℓ)`, where
`ℓ = dim_k (ker X) = dim_k (M ⧸ range X)`. -/
theorem card_solutions_eq_pow {π : R} (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] [Finite M] {X : Module.End R M}
    (hX : PiInverseCondition π X) :
    Nat.card (PiSolutions π X) =
      (Nat.card (DVRQuot π 1)) ^
        (torsionFinrank π hπ (LinearMap.ker X) (isTorsionBy_ker_range hX) *
         torsionFinrank π hπ (LinearMap.ker X) (isTorsionBy_ker_range hX)) :=
  card_solutions hπ hX (torsionFinrank_ker_eq_quotient hπ hX)

end PairCard

section Endomorphisms

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The linear equivalence `M ⧸ K → I` induced by an endomorphism `X` with
kernel `K` and range `I`. -/
private noncomputable def endoToLinearEquiv (K I : Submodule R M) (X : Module.End R M)
    (hker : LinearMap.ker X = K) (hrange : LinearMap.range X = I) :
    (M ⧸ K) ≃ₗ[R] I :=
  ((Submodule.quotEquivOfEq K (LinearMap.ker X) hker.symm).trans X.quotKerEquivRange).trans
    (LinearEquiv.ofEq (LinearMap.range X) I hrange)

/-- The endomorphism `M → M` associated to an equivalence `M ⧸ K ≃ₗ[R] I`. -/
private noncomputable def linearEquivToEndo (K I : Submodule R M)
    (e : (M ⧸ K) ≃ₗ[R] I) : Module.End R M :=
  I.subtype.comp (e.toLinearMap.comp K.mkQ)

lemma linearEquivToEndo_ker (K I : Submodule R M)
    (e : (M ⧸ K) ≃ₗ[R] I) :
    LinearMap.ker (linearEquivToEndo K I e) = K := by
  ext m
  constructor
  · intro hm
    rw [LinearMap.mem_ker] at hm
    have h1 : e (K.mkQ m) = 0 := by
      apply Subtype.ext
      simpa [linearEquivToEndo] using hm
    have h2 : K.mkQ m = 0 := (e.map_eq_zero_iff).mp h1
    exact (Submodule.Quotient.mk_eq_zero K).mp (by
      simpa [Submodule.mkQ_apply] using h2)
  · intro hm
    rw [LinearMap.mem_ker]
    have h2 : K.mkQ m = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hm
    simp [linearEquivToEndo, h2]

lemma linearEquivToEndo_range (K I : Submodule R M)
    (e : (M ⧸ K) ≃ₗ[R] I) :
    LinearMap.range (linearEquivToEndo K I e) = I := by
  apply le_antisymm
  · rintro _ ⟨m, rfl⟩
    exact (e (K.mkQ m)).2
  · intro y hy
    let yI : I := ⟨y, hy⟩
    obtain ⟨c, hc⟩ := e.surjective yI
    obtain ⟨m, hm⟩ := Submodule.mkQ_surjective K c
    refine ⟨m, ?_⟩
    change I.subtype (e (K.mkQ m)) = y
    rw [hm, hc]
    rfl

/-- Endomorphisms with prescribed kernel `K` and range `I` biject with linear
equivalences `M ⧸ K ≃ₗ[R] I`. -/
private noncomputable def endoEquivLinearEquiv (K I : Submodule R M) :
    { X : Module.End R M // LinearMap.ker X = K ∧ LinearMap.range X = I } ≃
      ((M ⧸ K) ≃ₗ[R] I) where
  toFun X := endoToLinearEquiv K I X.1 X.2.1 X.2.2
  invFun e := ⟨linearEquivToEndo K I e, linearEquivToEndo_ker K I e,
    linearEquivToEndo_range K I e⟩
  left_inv X := by
    apply Subtype.ext
    ext m
    simp [linearEquivToEndo, endoToLinearEquiv, Submodule.mkQ_apply]
  right_inv e := by
    apply LinearEquiv.ext
    intro c
    refine Submodule.Quotient.induction_on K c (fun m => ?_)
    apply Subtype.ext
    dsimp only [endoToLinearEquiv]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
    rw [Submodule.quotEquivOfEq_mk]
    rw [LinearEquiv.coe_ofEq_apply]
    rw [LinearMap.quotKerEquivRange_apply_mk]
    simp [linearEquivToEndo, Submodule.mkQ_apply]

/-- Cardinality of the set of endomorphisms with prescribed kernel and range. -/
theorem card_endo_ker_range (K I : Submodule R M) :
    Nat.card { X : Module.End R M // LinearMap.ker X = K ∧ LinearMap.range X = I } =
      Nat.card ((M ⧸ K) ≃ₗ[R] I) :=
  Nat.card_congr (endoEquivLinearEquiv K I)

/-- If `M ⧸ K ≃ₗ[R] I`, then the number of endomorphisms with kernel `K` and
range `I` is `|I ≃ₗ[R] I|`. -/
theorem card_endo_ker_range_of_equiv (K I : Submodule R M)
    (e : (M ⧸ K) ≃ₗ[R] I) :
    Nat.card { X : Module.End R M // LinearMap.ker X = K ∧ LinearMap.range X = I } =
      Nat.card (I ≃ₗ[R] I) := by
  rw [card_endo_ker_range]
  refine Nat.card_congr ?_
  exact
    { toFun := fun f => e.symm.trans f
      invFun := fun g => e.trans g
      left_inv := fun f => by
        apply LinearEquiv.ext
        intro x
        simp [LinearEquiv.trans_apply]
      right_inv := fun g => by
        apply LinearEquiv.ext
        intro x
        simp [LinearEquiv.trans_apply] }

end Endomorphisms

end H3Pair

namespace H3Pair

open scoped Pointwise

section LeadPairSum

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Finite M]

/-- The set of ordered `π`-inverse endomorphism pairs on `M`. -/
private abbrev PairSet (π : R) (M : Type*) [AddCommGroup M] [Module R M] :=
  {xy : Module.End R M × Module.End R M //
    xy.1 * xy.2 = π • (1 : Module.End R M) ∧
    xy.2 * xy.1 = π • (1 : Module.End R M)}

/-- Regroup a `π`-inverse pair by its first component `X`. -/
private noncomputable def pairEquivSigma (π : R) :
    PairSet π M ≃
      Σ X : {X : Module.End R M // PiInverseCondition π X}, PiSolutions π X.1 where
  toFun xy := by
    let X : Module.End R M := xy.1.1
    let Y : Module.End R M := xy.1.2
    have hXY : X * Y = π • (1 : Module.End R M) := xy.2.1
    have hYX : Y * X = π • (1 : Module.End R M) := xy.2.2
    exact ⟨⟨X, piInverseCondition_of_hasPiPartner ⟨Y, hXY, hYX⟩⟩, ⟨Y, hXY, hYX⟩⟩
  invFun X := ⟨(X.1.1, X.2.1), X.2.2⟩
  left_inv xy := by
    apply Subtype.ext
    rfl
  right_inv X := by
    rcases X with ⟨⟨X, hX⟩, ⟨Y, hXY, hYX⟩⟩
    rfl

/-- The weighted sum over all endomorphisms satisfying the `π`-inverse condition. -/
private noncomputable def condSum (π : R) (hπ : Irreducible π) : ℕ :=
  letI : Finite (Module.End R M) := by
    let ev : Module.End R M → (M → M) := fun f => f
    exact Finite.of_injective ev (fun f g h => by
      ext x
      exact congrFun h x)
  letI : Fintype (Module.End R M) := Fintype.ofFinite _
  letI : Fintype {X : Module.End R M // PiInverseCondition π X} :=
    Fintype.ofFinite _
  ∑ X : {X : Module.End R M // PiInverseCondition π X},
    (Nat.card (DVRQuot π 1)) ^
      (torsionFinrank π hπ (LinearMap.ker X.1) (isTorsionBy_ker_range X.2) *
       torsionFinrank π hπ (LinearMap.ker X.1) (isTorsionBy_ker_range X.2))

/-- Regrouping formula for the pair cardinality. -/
theorem card_pairSet_eq_condSum (π : R) (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] :
    Nat.card (PairSet π M) = condSum (M := M) π hπ := by
  classical
  haveI : Finite (Module.End R M) := by
    let ev : Module.End R M → (M → M) := fun f => f
    exact Finite.of_injective ev (fun f g h => by
      ext x
      exact congrFun h x)
  haveI : Finite (PairSet π M) := by infer_instance
  haveI : Finite {X : Module.End R M // PiInverseCondition π X} := by infer_instance
  haveI : Fintype (PairSet π M) := Fintype.ofFinite _
  haveI : Fintype {X : Module.End R M // PiInverseCondition π X} := Fintype.ofFinite _
  rw [Nat.card_congr (pairEquivSigma (R := R) (M := M) π)]
  rw [Nat.card_sigma]
  unfold condSum
  refine Finset.sum_congr ?_ ?_
  · ext X
    simp
  · intro X _
    exact card_solutions_eq_pow hπ X.2

end LeadPairSum

end H3Pair

namespace H3Pair

open scoped Pointwise

section LeadPairSum

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Finite M]

/-- Every submodule of a finite module is finite as a type. -/
lemma finite_submodule_subtype (S : Submodule R M) : Finite S :=
  Subtype.finite

/-- The type of submodules of a finite module is finite. -/
private instance finiteSubmoduleType : Finite (Submodule R M) := by
  refine Finite.of_injective (fun S : Submodule R M => (S : Set M)) ?_
  intro S T h
  ext x
  exact Set.ext_iff.mp h x

/-- Admissible kernel submodules: those annihilated by `π`. -/
private def IsAdmissibleKernel (π : R) (K : Submodule R M) : Prop :=
  K ≤ Submodule.torsionBy R M π

/-- Admissible range submodules: those containing `π • M`. -/
private def IsAdmissibleRange (π : R) (I : Submodule R M) : Prop :=
  ∀ m : M, π • m ∈ I

/-- An admissible kernel is annihilated by `π`. -/
lemma isTorsionBy_of_le_torsionBy {π : R} {K : Submodule R M}
    (hK : K ≤ Submodule.torsionBy R M π) : Module.IsTorsionBy R K π := by
  intro x
  apply Subtype.ext
  exact (Submodule.mem_torsionBy_iff π (x : M)).mp (hK x.2)

/-- Residue-field dimension of an admissible kernel. -/
private noncomputable def kernelDim (π : R) (hπ : Irreducible π)
    (K : Submodule R M) (hK : IsAdmissibleKernel π K) : ℕ :=
  torsionFinrank π hπ K (isTorsionBy_of_le_torsionBy hK)

/-- `kernelDim` depends only on the submodule, not on the admissibility proof. -/
lemma kernelDim_congr (π : R) (hπ : Irreducible π)
    {K L : Submodule R M} (hK : IsAdmissibleKernel π K)
    (hL : IsAdmissibleKernel π L) (h : K = L) :
    kernelDim π hπ K hK = kernelDim π hπ L hL := by
  cases h
  rfl

/-- `kernelDim` of the kernel of a `π`-inverse endomorphism equals that of any
admissible submodule equal to its kernel. -/
lemma kernelDim_ker_eq (π : R) (hπ : Irreducible π)
    {K : Submodule R M} (hK : IsAdmissibleKernel π K)
    {X : Module.End R M} (hX : PiInverseCondition π X)
    (hker : LinearMap.ker X = K) :
    kernelDim π hπ (LinearMap.ker X) hX.1 = kernelDim π hπ K hK :=
  kernelDim_congr π hπ hX.1 hK hker

/-- The kernel/range-regrouped weighted sum over admissible submodule pairs. -/
private noncomputable def condSumKI (π : R) (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] : ℕ :=
  letI : Fintype (Submodule R M) := Fintype.ofFinite _
  letI : Fintype {K : Submodule R M // IsAdmissibleKernel π K} := Fintype.ofFinite _
  letI : Fintype {I : Submodule R M // IsAdmissibleRange π I} := Fintype.ofFinite _
  ∑ K : {K : Submodule R M // IsAdmissibleKernel π K},
    ∑ I : {I : Submodule R M // IsAdmissibleRange π I},
      (Nat.card (DVRQuot π 1)) ^
          (kernelDim π hπ K.1 K.2 * kernelDim π hπ K.1 K.2) *
        Nat.card {X : Module.End R M // LinearMap.ker X = K.1 ∧ LinearMap.range X = I.1}

/-- Regrouping the weighted pair sum by kernel `K` and range `I`. -/
theorem card_pairSet_eq_condSumKI (π : R) (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] :
    Nat.card (PairSet π M) = condSumKI (M := M) π hπ := by
  classical
  rw [card_pairSet_eq_condSum π hπ]
  let AdK := {K : Submodule R M // IsAdmissibleKernel π K}
  let AdI := {I : Submodule R M // IsAdmissibleRange π I}
  let P := {X : Module.End R M // PiInverseCondition π X}
  let Fib : AdK → AdI → Type _ := fun K I =>
    {X : Module.End R M // LinearMap.ker X = K.1 ∧ LinearMap.range X = I.1}
  let q : ℕ := Nat.card (DVRQuot π 1)
  let w : P → ℕ := fun X =>
    q ^
      (torsionFinrank π hπ (LinearMap.ker X.1) (isTorsionBy_ker_range X.2) *
       torsionFinrank π hπ (LinearMap.ker X.1) (isTorsionBy_ker_range X.2))
  haveI : Finite (Module.End R M) := by
    let ev : Module.End R M → (M → M) := fun f => f
    exact Finite.of_injective ev (fun f g h => by
      ext x
      exact congrFun h x)
  haveI : Fintype (Module.End R M) := Fintype.ofFinite _
  haveI : Fintype P := Fintype.ofFinite _
  haveI : Fintype (Submodule R M) := Fintype.ofFinite _
  haveI : Fintype AdK := Fintype.ofFinite _
  haveI : Fintype AdI := Fintype.ofFinite _
  haveI : ∀ K I, Fintype (Fib K I) := fun K I => Fintype.ofFinite _
  have hcond : condSum (M := M) π hπ = ∑ X : P, w X := by
    unfold condSum
    refine Finset.sum_congr ?_ ?_
    · ext X
      simp
    · intro X _
      rfl
  rw [hcond]
  let E : (Σ K : AdK, Σ I : AdI, Fib K I) ≃ P :=
    { toFun := fun z => by
        rcases z with ⟨K, I, X⟩
        refine ⟨X.1, ?_⟩
        unfold PiInverseCondition
        rw [X.2.1, X.2.2]
        exact ⟨K.2, I.2⟩
      invFun := fun X =>
        ⟨⟨LinearMap.ker X.1, X.2.1⟩,
         ⟨LinearMap.range X.1, X.2.2⟩,
         ⟨X.1, rfl, rfl⟩⟩
      left_inv := by
        intro z
        rcases z with ⟨⟨K, hK⟩, ⟨I, hI⟩, ⟨X, hker, hrange⟩⟩
        dsimp only at hker hrange ⊢
        subst K
        subst I
        rfl
      right_inv := by
        intro X
        apply Subtype.ext
        rfl }
  rw [← Equiv.sum_comp E w]
  have hsig :
      (∑ z : (Σ K : AdK, Σ I : AdI, Fib K I), w (E z))
        = ∑ K : AdK, ∑ I : AdI, ∑ X : Fib K I, w (E ⟨K, ⟨I, X⟩⟩) := by
    rw [Fintype.sum_sigma' (f := fun (K : AdK) (inner : Σ I : AdI, Fib K I) =>
      w (E ⟨K, inner⟩))]
    refine Finset.sum_congr rfl ?_
    intro K _
    rw [Fintype.sum_sigma' (f := fun (I : AdI) (X : Fib K I) => w (E ⟨K, ⟨I, X⟩⟩))]
  rw [hsig]
  have hinner : ∀ (K : AdK) (I : AdI),
      (∑ X : Fib K I, w (E ⟨K, ⟨I, X⟩⟩)) =
        q ^ (kernelDim π hπ K.1 K.2 * kernelDim π hπ K.1 K.2) *
          Nat.card (Fib K I) := by
    intro K I
    have hconst : ∀ X : Fib K I,
        w (E ⟨K, ⟨I, X⟩⟩) =
          q ^ (kernelDim π hπ K.1 K.2 * kernelDim π hπ K.1 K.2) := by
      intro X
      have hwZ : w (E ⟨K, ⟨I, X⟩⟩) =
          q ^ (kernelDim π hπ (LinearMap.ker (E ⟨K, ⟨I, X⟩⟩).1)
                (E ⟨K, ⟨I, X⟩⟩).2.1 *
              kernelDim π hπ (LinearMap.ker (E ⟨K, ⟨I, X⟩⟩).1)
                (E ⟨K, ⟨I, X⟩⟩).2.1) := rfl
      rw [hwZ]
      have hE1 : (E ⟨K, ⟨I, X⟩⟩).1 = X.1 := rfl
      have hZker : LinearMap.ker (E ⟨K, ⟨I, X⟩⟩).1 = K.1 := by
        rw [hE1]
        exact X.2.1
      rw [kernelDim_ker_eq π hπ K.2 (E ⟨K, ⟨I, X⟩⟩).2 hZker]
    rw [Finset.sum_congr rfl (fun X _ => hconst X)]
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm]
    congr 1
    exact (Nat.card_eq_fintype_card).symm
  simp only [hinner]
  unfold condSumKI
  refine Finset.sum_congr ?_ ?_
  · ext K
    simp
  · intro K _
    refine Finset.sum_congr ?_ ?_
    · ext I
      simp
    · intro I _
      rfl

/-- When `M ⧸ K ≃ I`, endomorphisms with kernel `K` and range `I` are as many
as automorphisms of `I`. -/
theorem card_endo_ker_range_iso (π : R) (K I : Submodule R M)
    (hK : K ≤ Submodule.torsionBy R M π)
    (hI : ∀ m : M, π • m ∈ I)
    (h : Nonempty ((M ⧸ K) ≃ₗ[R] I)) :
    Nat.card {X : Module.End R M // LinearMap.ker X = K ∧ LinearMap.range X = I} =
      Nat.card (I ≃ₗ[R] I) := by
  rcases h with ⟨e⟩
  exact card_endo_ker_range_of_equiv K I e

/-- If there is no equivalence `M ⧸ K ≃ I`, then there are no endomorphisms
with kernel `K` and range `I`. -/
lemma card_endo_ker_range_eq_zero_of_not_nonempty (π : R) (K I : Submodule R M)
    (h : ¬ Nonempty ((M ⧸ K) ≃ₗ[R] I)) :
    Nat.card {X : Module.End R M // LinearMap.ker X = K ∧ LinearMap.range X = I} = 0 := by
  haveI : IsEmpty {X : Module.End R M // LinearMap.ker X = K ∧ LinearMap.range X = I} :=
    ⟨fun X => h ⟨endoToLinearEquiv K I X.1 X.2.1 X.2.2⟩⟩
  exact Nat.card_of_isEmpty

end LeadPairSum

end H3Pair

/-!
# H3 Part B: finite modules over a DVR, type sequences, and cyclic products
-/

open scoped BigOperators
open Submodule


namespace H3Class

section Basic

variable {R : Type u} [CommRing R]

/-- The cyclic quotient `R ⧸ (π ^ m)`. -/
private abbrev DVRQuot (π : R) (m : ℕ) : Type u :=
  R ⧸ Ideal.span ({π ^ m} : Set R)

/-- A finite product of cyclic quotients `R ⧸ (π ^ m_i)`. -/
private noncomputable abbrev CyclicProd (π : R) {n : ℕ} (m : Fin n → ℕ) : Type u :=
  (i : Fin n) → DVRQuot π (m i)

/-- Linear equivalence of cyclic quotients induced by equality of the exponents. -/
private noncomputable def DVRQuot_congr {π : R} {a b : ℕ} (h : a = b) :
    DVRQuot π a ≃ₗ[R] DVRQuot π b := by
  subst h
  exact LinearEquiv.refl R _

end Basic

section FiniteModule

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma pow_ne_zero_of_irreducible {π : R} (hπ : Irreducible π) (n : ℕ) :
    π ^ n ≠ 0 :=
  pow_ne_zero n hπ.ne_zero

/-- In a local ring, `1 - a` is a unit whenever `a` is a nonunit. -/
lemma isUnit_one_sub_of_not_isUnit {a : R} (ha : ¬ IsUnit a) : IsUnit (1 - a) := by
  apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
  exact mem_nonunits_iff.mpr ha

/-- Every element of a finite module over a DVR is annihilated by some power of a
chosen irreducible uniformizer. -/
lemma exists_pow_smul_eq_zero_of_finite {π : R} (hπ : Irreducible π)
    (N : Type v) [AddCommGroup N] [Module R N] [Finite N] (x : N) :
    ∃ n : ℕ, π ^ n • x = 0 := by
  classical
  let seq : ℕ → N := fun n => π ^ n • x
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · let d : ℕ := j - i
    have hdpos : 0 < d := Nat.sub_pos_of_lt hlt
    have hj : j = i + d := (Nat.add_sub_of_le hlt.le).symm
    have hEq' : π ^ i • x = π ^ i • (π ^ d • x) := by
      have h := hEq
      change π ^ i • x = π ^ j • x at h
      rw [hj, pow_add, mul_smul] at h
      exact h
    have hzero : π ^ i • ((1 - π ^ d) • x) = 0 := by
      rw [sub_smul, one_smul, smul_sub, sub_eq_zero]
      exact hEq'
    have hpow_not_unit : ¬ IsUnit (π ^ d) := by
      rw [isUnit_pow_iff_of_not_isUnit hπ.not_isUnit]
      exact hdpos.ne'
    have hunit : IsUnit (1 - π ^ d) := isUnit_one_sub_of_not_isUnit hpow_not_unit
    have hcomm : π ^ i • ((1 - π ^ d) • x) = (1 - π ^ d) • (π ^ i • x) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hcomm] at hzero
    exact ⟨i, (IsUnit.smul_eq_zero hunit).mp hzero⟩
  · let d : ℕ := i - j
    have hdpos : 0 < d := Nat.sub_pos_of_lt hgt
    have hi : i = j + d := (Nat.add_sub_of_le hgt.le).symm
    have hEq' : π ^ j • x = π ^ j • (π ^ d • x) := by
      have h := hEq.symm
      change π ^ j • x = π ^ i • x at h
      rw [hi, pow_add, mul_smul] at h
      exact h
    have hzero : π ^ j • ((1 - π ^ d) • x) = 0 := by
      rw [sub_smul, one_smul, smul_sub, sub_eq_zero]
      exact hEq'
    have hpow_not_unit : ¬ IsUnit (π ^ d) := by
      rw [isUnit_pow_iff_of_not_isUnit hπ.not_isUnit]
      exact hdpos.ne'
    have hunit : IsUnit (1 - π ^ d) := isUnit_one_sub_of_not_isUnit hpow_not_unit
    have hcomm : π ^ j • ((1 - π ^ d) • x) = (1 - π ^ d) • (π ^ j • x) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hcomm] at hzero
    exact ⟨j, (IsUnit.smul_eq_zero hunit).mp hzero⟩

/-- A finite module over a DVR is annihilated by some power of a chosen irreducible
uniformizer. -/
lemma exists_pow_smul_eq_zero_of_finite' {π : R} (hπ : Irreducible π)
    (N : Type v) [AddCommGroup N] [Module R N] [Finite N] :
    ∃ L : ℕ, ∀ x : N, π ^ L • x = 0 := by
  classical
  let F : Fintype N := Fintype.ofFinite N
  choose L hL using fun x : N => exists_pow_smul_eq_zero_of_finite hπ N x
  refine ⟨Finset.univ.sup L, fun x => ?_⟩
  have hle : L x ≤ Finset.univ.sup L :=
    Finset.le_sup (s := Finset.univ) (f := L) (Finset.mem_univ x)
  calc
    π ^ (Finset.univ.sup L) • x
        = π ^ (Finset.univ.sup L - L x + L x) • x := by rw [Nat.sub_add_cancel hle]
    _ = (π ^ (Finset.univ.sup L - L x) * π ^ L x) • x := by rw [pow_add]
    _ = π ^ (Finset.univ.sup L - L x) • (π ^ L x • x) := by rw [mul_smul]
    _ = 0 := by rw [hL x, smul_zero]

end FiniteModule

end H3Class

namespace H3Class

section Classification

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma pow_smul_DVRQuot_eq_zero (π : R) (m : ℕ) (z : DVRQuot π m) :
    π ^ m • z = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | _ x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact Ideal.mem_span_singleton'.mpr ⟨x, mul_comm x (π ^ m)⟩

lemma subsingleton_DVRQuot_zero (π : R) : Subsingleton (DVRQuot π 0) := by
  rw [DVRQuot, pow_zero]
  have h : Ideal.span ({1} : Set R) = ⊤ := by simp
  rw [h]
  infer_instance

/-- Primitive positive factors in a finite product: if a factor is subsingleton off `T`,
then the product over all indices is linearly equivalent to the product over `T`. -/
private noncomputable def piSubtypeEquivOfSubsingleton {α : Type*} [Fintype α]
    {M : α → Type v} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]
    (T : Finset α) (hT : ∀ a ∉ T, Subsingleton (M a)) :
    (∀ a, M a) ≃ₗ[R] (∀ a : {a // a ∈ T}, M a.1) := by
  classical
  exact
    { toFun := fun f a => f a.1
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl
      invFun := fun g a => if h : a ∈ T then g ⟨a, h⟩ else 0
      left_inv := by
        intro f
        funext a
        by_cases h : a ∈ T
        · simp [h]
        · change (if h : a ∈ T then f a else 0) = f a
          rw [dif_neg h]
          haveI : Subsingleton (M a) := hT a h
          exact Subsingleton.elim 0 (f a)
      right_inv := by
        intro g
        funext a
        simp [a.2] }

/-- **General classification of finite modules over a DVR via Smith normal form.**
Every finite module over a DVR is a finite product of cyclic quotients `R ⧸ (π ^ e i)`.
The exponents produced here are not necessarily positive. -/
theorem exists_cyclicProd_equiv_snf (π : R) (hπ : Irreducible π)
    (N : Type v) [AddCommGroup N] [Module R N] [Finite N] :
    ∃ (n : ℕ) (e : Fin n → ℕ), Nonempty (N ≃ₗ[R] CyclicProd π e) := by
  classical
  haveI : Module.Finite R N := Module.Finite.of_finite
  haveI : Module.FinitePresentation R N := Module.finitePresentation_of_finite R N
  obtain ⟨n, K, eQ, hKfg⟩ := Module.FinitePresentation.exists_fin R N
  let Q := (Fin n → R) ⧸ K
  haveI hQfin : Finite Q := Finite.of_equiv N eQ.toEquiv
  obtain ⟨L, hL⟩ := exists_pow_smul_eq_zero_of_finite' hπ Q
  -- Show that `π ^ L` maps the free module into `K`.
  let g : (Fin n → R) →ₗ[R] K :=
    { toFun := fun x => ⟨π ^ L • x, by
        have hq : π ^ L • (K.mkQ x) = 0 := hL (K.mkQ x)
        have hmk : K.mkQ (π ^ L • x) = 0 := by
          simpa [map_smul] using hq
        exact (Submodule.Quotient.mk_eq_zero (p := K)).mp hmk⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp [smul_add]
      map_smul' := by
        intro r x
        apply Subtype.ext
        simp [smul_smul, mul_comm] }
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hval : π ^ L • x = π ^ L • y := congrArg Subtype.val hxy
    ext i
    have hdiff : π ^ L • (x - y) = 0 := by
      rw [smul_sub, hval, sub_self]
    have hcoord : π ^ L * (x i - y i) = 0 := by
      have := congr_fun (show π ^ L • (x - y) = 0 from hdiff) i
      simpa [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] using this
    have hzi : x i - y i = 0 :=
      (mul_eq_zero.mp hcoord).resolve_left (pow_ne_zero_of_irreducible hπ L)
    exact sub_eq_zero.mp hzi
  have hle1 : Module.finrank R K ≤ Module.finrank R (Fin n → R) :=
    Submodule.finrank_le K
  have hle2 : Module.finrank R (Fin n → R) ≤ Module.finrank R K :=
    LinearMap.finrank_le_finrank_of_injective hg_inj
  have hfull : Module.finrank R K = Module.finrank R (Fin n → R) :=
    le_antisymm hle1 hle2
  let b := Pi.basisFun R (Fin n)
  let a : Fin n → R := Submodule.smithNormalFormCoeffs b hfull
  have hsnf : Q ≃ₗ[R] ((i : Fin n) → R ⧸ Ideal.span ({a i} : Set R)) :=
    K.quotientEquivPiSpan b hfull
  have ha_ne : ∀ i, a i ≠ 0 := fun i =>
    Submodule.smithNormalFormCoeffs_ne_zero b hfull i
  choose eexp u hexp using fun i =>
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (ha_ne i) hπ
  have hcoord : ∀ i, DVRQuot π (eexp i) ≃ₗ[R] R ⧸ Ideal.span ({a i} : Set R) := by
    intro i
    have hI : Ideal.span ({π ^ eexp i} : Set R) = Ideal.span ({a i} : Set R) := by
      rw [hexp i, Ideal.span_singleton_mul_left_unit (u i).isUnit]
    exact Submodule.quotEquivOfEq (p := Ideal.span ({π ^ eexp i} : Set R))
      (p' := Ideal.span ({a i} : Set R)) hI
  refine ⟨n, eexp, ⟨?_⟩⟩
  exact eQ.trans <| hsnf.trans <| LinearEquiv.piCongrRight fun i => (hcoord i).symm

end Classification

end H3Class

namespace H3Class

section PositiveClassification

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **Positive-exponent classification.** Every finite module over a DVR is a finite
product of cyclic quotients `R ⧸ (π ^ e i)` with all `e i > 0`. -/
theorem exists_cyclicProd_equiv_pos (π : R) (hπ : Irreducible π)
    (N : Type v) [AddCommGroup N] [Module R N] [Finite N] :
    ∃ (r : ℕ) (e : Fin r → ℕ), (∀ i, 0 < e i) ∧ Nonempty (N ≃ₗ[R] CyclicProd π e) := by
  classical
  obtain ⟨n, e0, ⟨eQ⟩⟩ := exists_cyclicProd_equiv_snf (R := R) π hπ N
  let T : Finset (Fin n) := Finset.univ.filter (fun i => 0 < e0 i)
  have hsub : ∀ i ∉ T, Subsingleton (DVRQuot π (e0 i)) := by
    intro i hi
    have hnot : ¬ 0 < e0 i := by
      intro hpos
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    have he0 : e0 i = 0 := Nat.eq_zero_of_not_pos hnot
    rw [he0]
    exact subsingleton_DVRQuot_zero π
  let equivSub : CyclicProd π e0 ≃ₗ[R] ((i : {i : Fin n // i ∈ T}) → DVRQuot π (e0 i.1)) :=
    piSubtypeEquivOfSubsingleton (R := R) (M := fun i => DVRQuot π (e0 i)) T hsub
  let S := {i : Fin n // i ∈ T}
  let r := Fintype.card S
  let τ : Fin r ≃ S := (Fintype.equivFin S).symm
  let epos : Fin r → ℕ := fun k => e0 (τ k).1
  have hpos : ∀ k, 0 < epos k := by
    intro k
    have hmem : (τ k).1 ∈ T := (τ k).2
    exact (Finset.mem_filter.mp hmem).2
  let reindex : ((i : S) → DVRQuot π (e0 i.1)) ≃ₗ[R] CyclicProd π epos :=
    (LinearEquiv.piCongrLeft R (φ := fun i : S => DVRQuot π (e0 i.1)) τ).symm
  refine ⟨r, epos, hpos, ⟨?_⟩⟩
  exact eQ.trans (equivSub.trans reindex)

/-- General classification of finite modules over a DVR as in the paper's formulation
(allowing zero exponents). -/
theorem exists_cyclicProd_equiv (π : R) (hπ : Irreducible π)
    (N : Type v) [AddCommGroup N] [Module R N] [Finite N] :
    ∃ (r : ℕ) (e : Fin r → ℕ), Nonempty (N ≃ₗ[R] CyclicProd π e) := by
  obtain ⟨r, e, _, h⟩ := exists_cyclicProd_equiv_pos (R := R) π hπ N
  exact ⟨r, e, h⟩

end PositiveClassification

end H3Class

namespace H3Class

section InvariantSequence

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The `π ^ s`-torsion submodule `N[π ^ s]` of `N`. -/
private def killed (π : R) (s : ℕ) (M : Type v) [AddCommGroup M] [Module R M] : Submodule R M :=
  LinearMap.ker ((π ^ s) • (LinearMap.id : M →ₗ[R] M))

lemma mem_killed {π : R} {s : ℕ} {M : Type v} [AddCommGroup M] [Module R M] {x : M} :
    x ∈ killed π s M ↔ π ^ s • x = 0 := by
  simp [killed, LinearMap.mem_ker]

/-- Length of a cyclic quotient `R ⧸ (π ^ m)` is `m`. -/
lemma length_DVRQuot (π : R) (hπ : Irreducible π) (m : ℕ) :
    Module.length R (DVRQuot π m) = m := by
  have hI : Ideal.span ({π ^ m} : Set R) = IsLocalRing.maximalIdeal R ^ m := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  let e : DVRQuot π m ≃ₗ[R] (R ⧸ IsLocalRing.maximalIdeal R ^ m) :=
    Submodule.quotEquivOfEq (p := Ideal.span ({π ^ m} : Set R))
      (p' := IsLocalRing.maximalIdeal R ^ m) hI
  rw [e.length_eq]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R m

/-- Length of a finite product of cyclic quotients is the sum of exponents. -/
lemma length_CyclicProd (π : R) (hπ : Irreducible π) {r : ℕ} (e : Fin r → ℕ) :
    Module.length R (CyclicProd π e) = ∑ i, (e i : ℕ∞) := by
  unfold CyclicProd
  rw [Module.length_pi_of_fintype]
  simp [length_DVRQuot π hπ]

/-- For `s ≤ m`, the `π ^ s`-torsion of `R ⧸ (π ^ m)` is cyclic of exponent `s`. -/
private noncomputable def killedDVRQuotEquiv (π : R) (hπ : Irreducible π) {s m : ℕ} (hsm : s ≤ m) :
    DVRQuot π s ≃ₗ[R] killed π s (DVRQuot π m) := by
  classical
  let ps : Submodule R R := Ideal.span ({π ^ s} : Set R)
  let pm : Submodule R R := Ideal.span ({π ^ m} : Set R)
  let f : R →ₗ[R] DVRQuot π m :=
    (π ^ (m - s)) • (Submodule.mkQ pm)
  have hker : ps ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    have hf : f (c * π ^ s) =
        π ^ (m - s) • (Submodule.Quotient.mk (c * π ^ s) : DVRQuot π m) := rfl
    rw [hf, ← Submodule.Quotient.mk_smul]
    have hprod : (π ^ (m - s)) • (c * π ^ s) = c * π ^ m := by
      rw [smul_eq_mul]
      calc
        π ^ (m - s) * (c * π ^ s) = c * (π ^ (m - s) * π ^ s) := by ring
        _ = c * π ^ m := by rw [← pow_add, Nat.sub_add_cancel hsm]
    rw [hprod, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩
  let F : DVRQuot π s →ₗ[R] DVRQuot π m := ps.liftQ f hker
  have hF_mk : ∀ r : R, F (Submodule.Quotient.mk r : DVRQuot π s) =
      π ^ (m - s) • (Submodule.Quotient.mk r : DVRQuot π m) := by
    intro r
    rfl
  let G : DVRQuot π s →ₗ[R] killed π s (DVRQuot π m) :=
    { toFun := fun x => ⟨F x, by
        induction x using Submodule.Quotient.induction_on with
        | _ r =>
          rw [mem_killed]
          change π ^ s • (π ^ (m - s) • (Submodule.Quotient.mk r : DVRQuot π m)) = 0
          rw [smul_smul, ← pow_add, show s + (m - s) = m by omega]
          exact pow_smul_DVRQuot_eq_zero π m _⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact map_add F x y
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact map_smul F r x }
  have hG_inj : Function.Injective G := by
    intro x y hxy
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      induction y using Submodule.Quotient.induction_on with
      | _ b =>
        have hFab : F (Submodule.Quotient.mk a : DVRQuot π s) =
            F (Submodule.Quotient.mk b : DVRQuot π s) := congrArg Subtype.val hxy
        have hsub : F (Submodule.Quotient.mk (a - b) : DVRQuot π s) = 0 := by
          rw [Submodule.Quotient.mk_sub, map_sub]
          exact sub_eq_zero.mpr hFab
        rw [hF_mk] at hsub
        have hmk : (Submodule.Quotient.mk ((π ^ (m - s)) • (a - b)) : DVRQuot π m) = 0 := by
          rw [Submodule.Quotient.mk_smul]
          exact hsub
        rw [Submodule.Quotient.mk_eq_zero] at hmk
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmk
        have hcancel : π ^ (m - s) * (a - b) = π ^ (m - s) * (c * π ^ s) := by
          rw [smul_eq_mul] at hc
          rw [← hc]
          calc
            c * π ^ m = c * (π ^ (m - s) * π ^ s) := by
              rw [← pow_add, Nat.sub_add_cancel hsm]
            _ = π ^ (m - s) * (c * π ^ s) := by ring
        have hne : π ^ (m - s) ≠ 0 := pow_ne_zero_of_irreducible hπ (m - s)
        have hdiff : a - b = c * π ^ s := mul_left_cancel₀ hne hcancel
        rw [Submodule.Quotient.eq]
        exact Ideal.mem_span_singleton'.mpr ⟨c, hdiff.symm⟩
  have hG_surj : Function.Surjective G := by
    intro y
    obtain ⟨r, hr⟩ : ∃ r : R, (Submodule.Quotient.mk r : DVRQuot π m) = y.val := by
      induction y.val using Submodule.Quotient.induction_on with
      | _ r => exact ⟨r, rfl⟩
    have hykill : π ^ s • (Submodule.Quotient.mk r : DVRQuot π m) = 0 := by
      have h := y.2
      rw [mem_killed] at h
      rw [← hr] at h
      exact h
    have hmk : (Submodule.Quotient.mk ((π ^ s) • r) : DVRQuot π m) = 0 := by
      rw [Submodule.Quotient.mk_smul]
      exact hykill
    rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul] at hmk
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmk
    have hb : c * π ^ (m - s) = r := by
      have h' : (c * π ^ (m - s)) * π ^ s = r * π ^ s := by
        calc
          (c * π ^ (m - s)) * π ^ s = c * (π ^ (m - s) * π ^ s) := by ring
          _ = c * π ^ m := by rw [← pow_add, Nat.sub_add_cancel hsm]
          _ = π ^ s * r := hc
          _ = r * π ^ s := by ring
      exact mul_right_cancel₀ (pow_ne_zero_of_irreducible hπ s) h'
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    apply Subtype.ext
    have hval : (G (Submodule.Quotient.mk c : DVRQuot π s)).val =
        (Submodule.Quotient.mk r : DVRQuot π m) := by
      change F (Submodule.Quotient.mk c : DVRQuot π s) = _
      rw [hF_mk, ← Submodule.Quotient.mk_smul]
      have hrc : (π ^ (m - s)) • c = r := by
        rw [smul_eq_mul, mul_comm, hb]
      rw [hrc]
    exact hval.trans hr
  exact LinearEquiv.ofBijective G ⟨hG_inj, hG_surj⟩

/-- Length of the `π ^ s`-torsion submodule of a cyclic quotient. -/
lemma length_killed_DVRQuot (π : R) (hπ : Irreducible π) (m s : ℕ) :
    Module.length R (killed π s (DVRQuot π m)) = min m s := by
  by_cases hsm : s ≤ m
  · let e := killedDVRQuotEquiv π hπ hsm
    calc
      Module.length R (killed π s (DVRQuot π m))
          = Module.length R (DVRQuot π s) := e.length_eq.symm
      _ = s := length_DVRQuot π hπ s
      _ = min m s := by exact_mod_cast (min_eq_right hsm).symm
  · have hms : m ≤ s := le_of_not_ge hsm
    have htop : killed π s (DVRQuot π m) = ⊤ := by
      ext z
      rw [mem_killed]
      simp only [Submodule.mem_top, iff_true]
      rw [show s = (s - m) + m by omega, pow_add, mul_smul]
      rw [pow_smul_DVRQuot_eq_zero π m z, smul_zero]
    calc
      Module.length R (killed π s (DVRQuot π m))
          = Module.length R (DVRQuot π m) := by rw [htop, Module.length_top]
      _ = m := length_DVRQuot π hπ m
      _ = min m s := by exact_mod_cast (min_eq_left hms).symm

/-- `π ^ s`-torsion of a product is the product of the `π ^ s`-torsions. -/
private noncomputable def killedPiEquiv (π : R) (s : ℕ) {ι : Type*} (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    killed π s (∀ i, M i) ≃ₗ[R] (∀ i, killed π s (M i)) :=
  { toFun := fun x i => ⟨x.1 i, by
      have hx : π ^ s • x.1 = 0 := by
        have h := x.2
        rw [mem_killed] at h
        exact h
      rw [mem_killed]
      have hxi := congr_fun hx i
      simpa [Pi.smul_apply] using hxi⟩
    map_add' := by
      intro x y
      ext i
      rfl
    map_smul' := by
      intro r x
      ext i
      rfl
    invFun := fun f => ⟨fun i => (f i).1, by
      rw [mem_killed]
      funext i
      have hi : π ^ s • (f i).1 = 0 := by
        have h := (f i).2
        rw [mem_killed] at h
        exact h
      simpa [Pi.smul_apply] using hi⟩
    left_inv := by
      intro x
      apply Subtype.ext
      rfl
    right_inv := by
      intro f
      funext i
      apply Subtype.ext
      rfl }

/-- Length of the `π ^ s`-torsion of a cyclic product. -/
lemma length_killed_CyclicProd (π : R) (hπ : Irreducible π) (s : ℕ) {r : ℕ}
    (e : Fin r → ℕ) :
    Module.length R (killed π s (CyclicProd π e)) =
      ∑ i, (min (e i) s : ℕ∞) := by
  let equiv := killedPiEquiv (R := R) π s (fun i : Fin r => DVRQuot π (e i))
  rw [equiv.length_eq, Module.length_pi_of_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [length_killed_DVRQuot π hπ]
  by_cases h : e i ≤ s
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right (le_of_not_ge h),
      min_eq_right (by exact_mod_cast le_of_not_ge h)]

/-- Intrinsic type sequence of a finite DVR module, defined from lengths of
`π ^ s`-torsion submodules.  Its `s`-th entry counts the number of invariant factors
at least `s + 1`. -/
private noncomputable def typeSeq (π : R) (N : Type v) [AddCommGroup N] [Module R N] (s : ℕ) : ℕ :=
  (Module.length R (killed π (s + 1) N)).toNat -
    (Module.length R (killed π s N)).toNat

/-- A linear equivalence restricts to an equivalence of `π ^ s`-torsion submodules. -/
private noncomputable def killedEquivOfLinearEquiv (π : R) (s : ℕ) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : killed π s M ≃ₗ[R] killed π s N where
  toFun := fun x => ⟨e x.1, by
    have hx : π ^ s • x.1 = 0 := (mem_killed).mp x.2
    rw [mem_killed]
    calc
      π ^ s • e x.1 = e (π ^ s • x.1) := (map_smul e (π ^ s) x.1).symm
      _ = e 0 := by rw [hx]
      _ = 0 := map_zero e⟩
  invFun := fun y => ⟨e.symm y.1, by
    have hy : π ^ s • y.1 = 0 := (mem_killed).mp y.2
    rw [mem_killed]
    calc
      π ^ s • e.symm y.1 = e.symm (π ^ s • y.1) := (map_smul e.symm (π ^ s) y.1).symm
      _ = e.symm 0 := by rw [hy]
      _ = 0 := map_zero e.symm⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    exact map_add e x.1 y.1
  map_smul' := by
    intro r x
    apply Subtype.ext
    exact map_smul e r x.1
  left_inv := by
    intro x
    apply Subtype.ext
    exact e.symm_apply_apply x.1
  right_inv := by
    intro y
    apply Subtype.ext
    exact e.apply_symm_apply y.1

lemma length_killed_eq_of_linearEquiv (π : R) (s : ℕ) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    Module.length R (killed π s M) = Module.length R (killed π s N) :=
  (killedEquivOfLinearEquiv π s e).length_eq

/-- The type sequence is invariant under linear equivalence. -/
lemma typeSeq_eq_of_linearEquiv (π : R) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (s : ℕ) :
    typeSeq π M s = typeSeq π N s := by
  unfold typeSeq
  rw [length_killed_eq_of_linearEquiv π (s + 1) e,
    length_killed_eq_of_linearEquiv π s e]

lemma min_succ_sub_min (a s : ℕ) :
    min a (s + 1) - min a s = if s + 1 ≤ a then 1 else 0 := by
  by_cases h : s + 1 ≤ a
  · have hsa : s ≤ a := by omega
    rw [min_eq_right h, min_eq_right hsa, if_pos h]
    omega
  · have has : a ≤ s := by omega
    have has' : a ≤ s + 1 := by omega
    rw [min_eq_left has', min_eq_left has, if_neg h, Nat.sub_self]

/-- The type sequence of a cyclic product is the counting sequence of its exponents:
its `s`-th entry is `#{i | s + 1 ≤ e i}`. -/
lemma typeSeq_cyclicProd (π : R) (hπ : Irreducible π) {r : ℕ} (e : Fin r → ℕ) (s : ℕ) :
    typeSeq π (CyclicProd π e) s =
      (Finset.univ.filter (fun i : Fin r => s + 1 ≤ e i)).card := by
  have hlen : ∀ k : ℕ,
      (Module.length R (killed π k (CyclicProd π e))).toNat =
        ∑ i : Fin r, min (e i) k := by
    intro k
    rw [length_killed_CyclicProd π hπ k e]
    rw [show (∑ i : Fin r, (min (e i) k : ℕ∞)) =
        ∑ i ∈ Finset.univ, (min (e i) k : ℕ∞) by simp]
    rw [ENat.toNat_sum]
    · apply Finset.sum_congr rfl
      intro i _
      exact ENat.toNat_natCast _
    · intro i _
      exact ENat.natCast_ne_top _
  unfold typeSeq
  rw [hlen (s + 1), hlen s]
  have hsub : (∑ i : Fin r, min (e i) (s + 1)) - (∑ i : Fin r, min (e i) s) =
      ∑ i : Fin r, (min (e i) (s + 1) - min (e i) s) := by
    have h := Finset.sum_tsub_distrib (s := Finset.univ)
      (f := fun i : Fin r => min (e i) (s + 1))
      (g := fun i : Fin r => min (e i) s)
      (by
        intro i _
        exact min_le_min le_rfl (Nat.le_succ s))
    simpa using h.symm
  rw [hsub]
  simp_rw [min_succ_sub_min]
  have hcard := Finset.sum_boole (R := ℕ) (p := fun i : Fin r => s + 1 ≤ e i) Finset.univ
  simpa using hcard

/-- Every cyclic product is equivalent to one with strictly positive exponents. -/
theorem exists_pos_cyclicProd_equiv (π : R) {r : ℕ} (e : Fin r → ℕ) :
    ∃ (r' : ℕ) (e' : Fin r' → ℕ),
      (∀ i, 0 < e' i) ∧ Nonempty (CyclicProd π e ≃ₗ[R] CyclicProd π e') := by
  classical
  let T : Finset (Fin r) := Finset.univ.filter (fun i => 0 < e i)
  have hsub : ∀ i ∉ T, Subsingleton (DVRQuot π (e i)) := by
    intro i hi
    have hnot : ¬ 0 < e i := by
      intro hpos
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    have he : e i = 0 := Nat.eq_zero_of_not_pos hnot
    rw [he]
    exact subsingleton_DVRQuot_zero π
  let equivSub : CyclicProd π e ≃ₗ[R] ((i : {i : Fin r // i ∈ T}) → DVRQuot π (e i.1)) :=
    piSubtypeEquivOfSubsingleton (R := R) (M := fun i => DVRQuot π (e i)) T hsub
  let S := {i : Fin r // i ∈ T}
  let r' := Fintype.card S
  let τ : Fin r' ≃ S := (Fintype.equivFin S).symm
  let e' : Fin r' → ℕ := fun k => e (τ k).1
  have hpos : ∀ k, 0 < e' k := by
    intro k
    have hmem : (τ k).1 ∈ T := (τ k).2
    exact (Finset.mem_filter.mp hmem).2
  let reindex : ((i : S) → DVRQuot π (e i.1)) ≃ₗ[R] CyclicProd π e' :=
    (LinearEquiv.piCongrLeft R (φ := fun i : S => DVRQuot π (e i.1)) τ).symm
  refine ⟨r', e', hpos, ⟨?_⟩⟩
  exact equivSub.trans reindex

lemma card_subtype_exp_zero_of_pos {r : ℕ} {e : Fin r → ℕ} (he : ∀ i, 0 < e i) :
    Fintype.card {i : Fin r // e i = 0} = 0 := by
  classical
  rw [Fintype.card_subtype]
  have hempty : (Finset.univ.filter (fun i : Fin r => e i = 0)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hi
    have hpos := he i
    omega
  rw [hempty]
  simp

lemma card_subtype_exp_eq {r : ℕ} {e : Fin r → ℕ} (t : ℕ) :
    Fintype.card {i : Fin r // e i = t + 1} =
      (Finset.univ.filter (fun i : Fin r => t + 1 ≤ e i)).card -
        (Finset.univ.filter (fun i : Fin r => t + 2 ≤ e i)).card := by
  classical
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter (fun i : Fin r => e i = t + 1)) =
      (Finset.univ.filter (fun i : Fin r => t + 1 ≤ e i)) \
        (Finset.univ.filter (fun i : Fin r => t + 2 ≤ e i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · intro h
      exact ⟨by omega, by omega⟩
    · intro ⟨h1, h2⟩
      omega
  have hsub : (Finset.univ.filter (fun i : Fin r => t + 2 ≤ e i)) ⊆
      (Finset.univ.filter (fun i : Fin r => t + 1 ≤ e i)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  rw [hfilt, Finset.card_sdiff_of_subset hsub]

/-- Conjugate partition counting sequence `λ'_s = #{i | s + 1 ≤ λ_i}` (zero-indexed). -/
private def conjugatePartition {r : ℕ} (e : Fin r → ℕ) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => s + 1 ≤ e i)).card

lemma typeSeq_cyclicProd_eq_conjugatePartition (π : R) (hπ : Irreducible π)
    {r : ℕ} (e : Fin r → ℕ) (s : ℕ) :
    typeSeq π (CyclicProd π e) s = conjugatePartition e s :=
  typeSeq_cyclicProd π hπ e s

/-- Multiplicity of the part `s + 1` as a difference of conjugate-partition entries. -/
lemma card_exp_eq_sub_conjugatePartition {r : ℕ} {e : Fin r → ℕ} (s : ℕ) :
    Fintype.card {i : Fin r // e i = s + 1} =
      conjugatePartition e s - conjugatePartition e (s + 1) := by
  classical
  rw [card_subtype_exp_eq s]
  rfl


lemma card_fiber_eq_of_pos_typeSeq_eq (π : R) (hπ : Irreducible π)
    {r r' : ℕ} {e : Fin r → ℕ} {e' : Fin r' → ℕ}
    (he : ∀ i, 0 < e i) (he' : ∀ j, 0 < e' j)
    (ht : ∀ s, typeSeq π (CyclicProd π e) s = typeSeq π (CyclicProd π e') s)
    (k : ℕ) :
    Fintype.card {i : Fin r // e i = k} = Fintype.card {j : Fin r' // e' j = k} := by
  classical
  cases k with
  | zero =>
    rw [card_subtype_exp_zero_of_pos he, card_subtype_exp_zero_of_pos he']
  | succ t =>
    rw [card_subtype_exp_eq t, card_subtype_exp_eq (e := e') t]
    have h1 := ht t
    have h2 := ht (t + 1)
    rw [typeSeq_cyclicProd π hπ, typeSeq_cyclicProd π hπ] at h1
    rw [typeSeq_cyclicProd π hπ, typeSeq_cyclicProd π hπ] at h2
    rw [h1, h2]

/-- **Uniqueness of positive cyclic models.** Two positive cyclic products with the same
type sequence are linearly isomorphic. -/
theorem cyclicProd_equiv_of_typeSeq_eq_pos (π : R) (hπ : Irreducible π)
    {r r' : ℕ} {e : Fin r → ℕ} {e' : Fin r' → ℕ}
    (he : ∀ i, 0 < e i) (he' : ∀ j, 0 < e' j)
    (ht : ∀ s, typeSeq π (CyclicProd π e) s = typeSeq π (CyclicProd π e') s) :
    Nonempty (CyclicProd π e ≃ₗ[R] CyclicProd π e') := by
  classical
  have hcard := fun k => card_fiber_eq_of_pos_typeSeq_eq π hπ he he' ht k
  let α := Sigma (fun k : ℕ => {i : Fin r // e i = k})
  let β := Sigma (fun k : ℕ => {j : Fin r' // e' j = k})
  let ε : α ≃ β := Equiv.sigmaCongrRight (fun k =>
    Fintype.equivOfCardEq (hcard k))
  let σ : Fin r ≃ Fin r' :=
    (Equiv.sigmaFiberEquiv e).symm.trans (ε.trans (Equiv.sigmaFiberEquiv e'))
  have hσ : ∀ i : Fin r, e i = e' (σ i) := by
    intro i
    have hsymm : (Equiv.sigmaFiberEquiv e).symm i = ⟨e i, ⟨i, rfl⟩⟩ := by
      simp [Equiv.sigmaFiberEquiv]
    have hval : e' (σ i) = (ε ((Equiv.sigmaFiberEquiv e).symm i)).1 := by
      change e' ((Equiv.sigmaFiberEquiv e') (ε ((Equiv.sigmaFiberEquiv e).symm i))) = _
      exact (ε ((Equiv.sigmaFiberEquiv e).symm i)).2.property
    rw [hval, hsymm]
    rfl
  let step1 : CyclicProd π e ≃ₗ[R] ((i : Fin r) → DVRQuot π (e' (σ i))) :=
    LinearEquiv.piCongrRight (fun i => DVRQuot_congr (π := π) (hσ i))
  let step2 : ((i : Fin r) → DVRQuot π (e' (σ i))) ≃ₗ[R] CyclicProd π e' :=
    LinearEquiv.piCongrLeft R (φ := fun j : Fin r' => DVRQuot π (e' j)) σ
  exact ⟨step1.trans step2⟩

/-- **Cyclic-product uniqueness from the type sequence** (arbitrary exponents). -/
theorem cyclicProd_equiv_of_typeSeq_eq (π : R) (hπ : Irreducible π)
    {r r' : ℕ} (e : Fin r → ℕ) (e' : Fin r' → ℕ)
    (ht : ∀ s, typeSeq π (CyclicProd π e) s = typeSeq π (CyclicProd π e') s) :
    Nonempty (CyclicProd π e ≃ₗ[R] CyclicProd π e') := by
  obtain ⟨r1, e1, he1, ⟨eq1⟩⟩ := exists_pos_cyclicProd_equiv (R := R) π e
  obtain ⟨r2, e2, he2, ⟨eq2⟩⟩ := exists_pos_cyclicProd_equiv (R := R) π e'
  have ht12 : ∀ s, typeSeq π (CyclicProd π e1) s =
      typeSeq π (CyclicProd π e2) s := by
    intro s
    have h1 : typeSeq π (CyclicProd π e) s = typeSeq π (CyclicProd π e1) s :=
      typeSeq_eq_of_linearEquiv π eq1 s
    have h2 : typeSeq π (CyclicProd π e') s = typeSeq π (CyclicProd π e2) s :=
      typeSeq_eq_of_linearEquiv π eq2 s
    exact h1.symm.trans ((ht s).trans h2)
  obtain ⟨eq12⟩ := cyclicProd_equiv_of_typeSeq_eq_pos π hπ he1 he2 ht12
  exact ⟨eq1.trans (eq12.trans eq2.symm)⟩

/-- **Classification by the intrinsic type sequence** for finite DVR modules:
two finite modules are linearly isomorphic iff all their type-sequence entries agree. -/
theorem nonempty_linearEquiv_iff_typeSeq_eq (π : R) (hπ : Irreducible π)
    (M : Type v) [AddCommGroup M] [Module R M] [Finite M]
    (N : Type w) [AddCommGroup N] [Module R N] [Finite N] :
    Nonempty (M ≃ₗ[R] N) ↔
      ∀ s : ℕ, typeSeq π M s = typeSeq π N s := by
  constructor
  · rintro ⟨e⟩ s
    exact typeSeq_eq_of_linearEquiv π e s
  · intro ht
    obtain ⟨r, e, he, ⟨eM⟩⟩ := exists_cyclicProd_equiv_pos (R := R) π hπ M
    obtain ⟨r', e', he', ⟨eN⟩⟩ := exists_cyclicProd_equiv_pos (R := R) π hπ N
    have htCyc : ∀ s, typeSeq π (CyclicProd π e) s =
        typeSeq π (CyclicProd π e') s := by
      intro s
      have hM : typeSeq π M s = typeSeq π (CyclicProd π e) s :=
        typeSeq_eq_of_linearEquiv π eM s
      have hN : typeSeq π N s = typeSeq π (CyclicProd π e') s :=
        typeSeq_eq_of_linearEquiv π eN s
      exact hM.symm.trans ((ht s).trans hN)
    obtain ⟨eqCyc⟩ := cyclicProd_equiv_of_typeSeq_eq π hπ e e' htCyc
    exact ⟨eM.trans (eqCyc.trans eN.symm)⟩

/-- **Quotient criterion**: a quotient `M ⧸ K` is isomorphic to `N` iff their type
sequences agree. -/
theorem quotient_equiv_iff_typeSeq_eq (π : R) (hπ : Irreducible π)
    (M : Type v) [AddCommGroup M] [Module R M] [Finite M] (K : Submodule R M)
    (N : Type w) [AddCommGroup N] [Module R N] [Finite N] :
    Nonempty ((M ⧸ K) ≃ₗ[R] N) ↔
      ∀ s : ℕ, typeSeq π (M ⧸ K) s = typeSeq π N s := by
  haveI : Finite (M ⧸ K) :=
    Finite.of_surjective (Submodule.mkQ K) (Submodule.mkQ_surjective K)
  exact nonempty_linearEquiv_iff_typeSeq_eq π hπ (M ⧸ K) N

end InvariantSequence

section TypeFormulas

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Image of multiplication by `π ^ s` on `M`. -/
private noncomputable def powImage (π : R) (s : ℕ) (M : Type v)
    [AddCommGroup M] [Module R M] : Submodule R M :=
  LinearMap.range ((π ^ s) • (LinearMap.id : M →ₗ[R] M))

@[simp]
lemma mem_powImage {π : R} {s : ℕ} {M : Type v} [AddCommGroup M] [Module R M] {x : M} :
    x ∈ powImage π s M ↔ ∃ y : M, π ^ s • y = x := by
  simp [powImage, LinearMap.mem_range]

lemma powImage_pi_iff (π : R) (s : ℕ) {k : ℕ} (e : Fin k → ℕ)
    (x : CyclicProd π e) :
    x ∈ powImage π s (CyclicProd π e) ↔
      ∀ i : Fin k, x i ∈ powImage π s (DVRQuot π (e i)) := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, by
      change π ^ s • y i = (π ^ s • y) i
      simp [Pi.smul_apply]⟩
  · intro hx
    choose y hy using hx
    refine ⟨y, ?_⟩
    funext i
    have h := hy i
    simpa [Pi.smul_apply] using h

lemma powImage_bot_of_le_DVRQuot (π : R) {s m : ℕ} (hms : m ≤ s) :
    powImage π s (DVRQuot π m) = ⊥ := by
  ext x
  rw [mem_powImage]
  simp only [Submodule.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩
    have hs : s = (s - m) + m := by omega
    rw [hs, pow_add, mul_smul]
    rw [pow_smul_DVRQuot_eq_zero π m y, smul_zero]
  · intro hx
    rw [hx]
    exact ⟨0, by simp⟩

/-- The `π ^ s`-torsion of a module killed by `π` is the whole module (for `s ≥ 1`). -/
lemma killed_one_le_killed (π : R) {s : ℕ} (hs : 1 ≤ s) (M : Type v)
    [AddCommGroup M] [Module R M] :
    killed π 1 M ≤ killed π s M := by
  intro x hx
  rw [mem_killed] at hx ⊢
  rw [pow_one] at hx
  have hs' : s = (s - 1) + 1 := by omega
  rw [hs', pow_succ, mul_smul, hx, smul_zero]

/-- Socle coordinate vector `π ^ (e i - 1) • e_i` in a cyclic product. -/
private noncomputable def socleVecM (π : R) {k : ℕ} (e : Fin k → ℕ) (i : Fin k) :
    CyclicProd π e :=
  Pi.single i (if h : 0 < e i then π ^ (e i - 1) • (1 : DVRQuot π (e i)) else 0)

/-- The decreasing socle flag `G_s` spanned by the surviving socle coordinates. -/
private noncomputable def flagG (π : R) {k : ℕ} (e : Fin k → ℕ) (s : ℕ) :
    Submodule R (CyclicProd π e) :=
  Submodule.span R
    {x : CyclicProd π e | ∃ i : Fin k, s < e i ∧ x = socleVecM π e i}

lemma pi_smul_socleVecM_eq_zero (π : R) {k : ℕ} (e : Fin k → ℕ) (i : Fin k) :
    π • socleVecM π e i = 0 := by
  classical
  unfold socleVecM
  ext j
  by_cases hji : j = i
  · subst j
    by_cases hpos : 0 < e i
    · simp only [Pi.single_eq_same, Pi.smul_apply, Pi.zero_apply, dif_pos hpos]
      rw [smul_smul]
      have hpow : π * π ^ (e i - 1) = π ^ (e i) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [hpow]
      exact pow_smul_DVRQuot_eq_zero π (e i) _
    · simp [Pi.single_eq_same, hpos]
  · simp [Pi.single_eq_of_ne hji, Pi.smul_apply, hji]

lemma flagG_le_killed_one (π : R) {k : ℕ} (e : Fin k → ℕ) (s : ℕ) :
    flagG π e s ≤ killed π 1 (CyclicProd π e) := by
  classical
  apply Submodule.span_le.mpr
  rintro x ⟨i, hi, rfl⟩
  change socleVecM π e i ∈ killed π 1 (CyclicProd π e)
  rw [mem_killed, pow_one]
  exact pi_smul_socleVecM_eq_zero π e i

lemma socleVecM_mem_powImage (π : R) {k : ℕ} (e : Fin k → ℕ) (s : ℕ)
    {i : Fin k} (hi : s < e i) :
    socleVecM π e i ∈ powImage π s (CyclicProd π e) := by
  classical
  rw [mem_powImage]
  refine ⟨Pi.single i (if h : 0 < e i then π ^ (e i - 1 - s) • (1 : DVRQuot π (e i)) else 0), ?_⟩
  have hpos : 0 < e i := by omega
  have hcast : e i - 1 = s + (e i - 1 - s) := by omega
  ext j
  by_cases hji : j = i
  · subst j
    simp only [socleVecM, Pi.single_eq_same, dif_pos hpos, Pi.smul_apply]
    change π ^ s • (π ^ (e i - 1 - s) • (1 : DVRQuot π (e i))) =
      π ^ (e i - 1) • (1 : DVRQuot π (e i))
    rw [smul_smul, ← pow_add, show s + (e i - 1 - s) = e i - 1 by omega]
  · simp [socleVecM, Pi.smul_apply, hji]

lemma killedDVRQuotEquiv_mk_one (π : R) (hπ : Irreducible π) {m : ℕ} (hm : 1 ≤ m) :
    ((killedDVRQuotEquiv π hπ (s := 1) (m := m) hm)
      (Submodule.Quotient.mk (1 : R) : DVRQuot π 1)).1 =
        π ^ (m - 1) • (1 : DVRQuot π m) := by
  rfl

lemma exists_eq_smul_socle_DVRQuot (π : R) (hπ : Irreducible π) {m : ℕ} (hm : 0 < m)
    {z : DVRQuot π m} (hz : z ∈ killed π 1 (DVRQuot π m)) :
    ∃ r : R, z = r • (π ^ (m - 1) • (1 : DVRQuot π m)) := by
  classical
  have hm1 : 1 ≤ m := hm
  let e := killedDVRQuotEquiv π hπ (s := 1) (m := m) hm1
  let w : DVRQuot π 1 := e.symm ⟨z, hz⟩
  obtain ⟨r, hr⟩ : ∃ r : R, (Submodule.Quotient.mk r : DVRQuot π 1) = w := by
    induction w using Submodule.Quotient.induction_on with
    | _ c => exact ⟨c, rfl⟩
  refine ⟨r, ?_⟩
  have hw : w = r • (Submodule.Quotient.mk (1 : R) : DVRQuot π 1) := by
    rw [← hr, ← Submodule.Quotient.mk_smul]
    congr 1
    simp
  have hzval : z = (e w).1 := by
    have := e.apply_symm_apply ⟨z, hz⟩
    exact congrArg Subtype.val this.symm
  calc
    z = (e w).1 := hzval
    _ = (e (r • (Submodule.Quotient.mk (1 : R) : DVRQuot π 1))).1 := by rw [hw]
    _ = (r • e (Submodule.Quotient.mk (1 : R) : DVRQuot π 1)).1 := by rw [map_smul]
    _ = r • (e (Submodule.Quotient.mk (1 : R) : DVRQuot π 1)).1 := rfl
    _ = r • (π ^ (m - 1) • (1 : DVRQuot π m)) := by
      rw [killedDVRQuotEquiv_mk_one π hπ hm1]

lemma flagG_eq_inf_powImage (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (s : ℕ) :
    flagG π e s =
      killed π 1 (CyclicProd π e) ⊓ powImage π s (CyclicProd π e) := by
  classical
  apply le_antisymm
  · intro x hx
    constructor
    · exact flagG_le_killed_one π e s hx
    · have hle : flagG π e s ≤ powImage π s (CyclicProd π e) := by
        rw [flagG]
        apply Submodule.span_le.mpr
        intro y hy
        obtain ⟨i, hi, rfl⟩ := hy
        exact socleVecM_mem_powImage π e s hi
      exact hle hx
  · intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨hxkill, hxpow⟩ := hx
    have hkill_i : ∀ i : Fin k, π • x i = 0 := by
      intro i
      have hx' : π ^ 1 • x = 0 := (mem_killed).mp hxkill
      rw [pow_one] at hx'
      have h := congr_fun hx' i
      simpa [Pi.smul_apply] using h
    have hrep : ∀ i : Fin k, s < e i →
        ∃ r : R, x i = r • (if h : 0 < e i then π ^ (e i - 1) • (1 : DVRQuot π (e i)) else 0) := by
      intro i hi
      have hpos : 0 < e i := by omega
      have hk : x i ∈ killed π 1 (DVRQuot π (e i)) := by
        rw [mem_killed, pow_one]
        exact hkill_i i
      obtain ⟨r, hr⟩ := exists_eq_smul_socle_DVRQuot π hπ hpos hk
      refine ⟨r, ?_⟩
      rw [dif_pos hpos]
      exact hr
    have hzero : ∀ i : Fin k, ¬ s < e i → x i = 0 := by
      intro i hi
      have hms : e i ≤ s := le_of_not_gt hi
      have hmem : x i ∈ powImage π s (DVRQuot π (e i)) :=
        (powImage_pi_iff π s e x).mp hxpow i
      rw [powImage_bot_of_le_DVRQuot π hms] at hmem
      simpa using hmem
    let T : Finset (Fin k) := Finset.univ.filter (fun i => s < e i)
    let q : Fin k → R := fun i =>
      if h : s < e i then Classical.choose (hrep i h) else 0
    have hq : ∀ i : Fin k, s < e i → x i = q i •
        (if h' : 0 < e i then π ^ (e i - 1) • (1 : DVRQuot π (e i)) else 0) := by
      intro i h
      simp only [q, dif_pos h]
      exact Classical.choose_spec (hrep i h)
    have hsum : x = ∑ i ∈ T, q i • socleVecM π e i := by
      funext j
      rw [Finset.sum_apply]
      by_cases hsj : s < e j
      · have hjT : j ∈ T := by simp [T, hsj]
        rw [Finset.sum_eq_single j]
        · have hpos : 0 < e j := by omega
          change x j = q j • (socleVecM π e j) j
          rw [socleVecM, Pi.single_eq_same, dif_pos hpos]
          have hqj := hq j hsj
          rw [dif_pos hpos] at hqj
          exact hqj
        · intro i hi hne
          change q i • (socleVecM π e i) j = 0
          rw [socleVecM, Pi.single_eq_of_ne (Ne.symm hne), smul_zero]
        · intro hjnot
          exact absurd hjT hjnot
      · have hsumzero : ∑ i ∈ T, (q i • socleVecM π e i) j = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hsi : s < e i := by simpa [T] using hi
          have hne : i ≠ j := by
            intro heq
            subst heq
            exact hsj hsi
          change q i • (socleVecM π e i) j = 0
          rw [socleVecM, Pi.single_eq_of_ne (Ne.symm hne), smul_zero]
        rw [hsumzero, hzero j hsj]
    rw [hsum]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨i, ?_, rfl⟩
    simpa [T] using hi


end TypeFormulas

end H3Class

/-!
# Finite-field subspace counts relative to a flag (H3 Hall numbers)

This file formalizes the direct finite-field counting lemmas behind
formulas (9) and (12) in the proof of `mo-487945.R1.H3`.
-/

open scoped BigOperators
open Module

namespace H3Hall


variable {F : Type u} [Field F] [Fintype F]

/-- Cardinality of the space of linear maps between finite-dimensional
vector spaces over a finite field. -/
lemma card_linearMap {U Y : Type*} [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup Y] [Module F Y] [Module.Finite F Y] :
    Nat.card (U →ₗ[F] Y) = Nat.card F ^ (finrank F U * finrank F Y) := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := U →ₗ[F] Y)]
  congr 1
  exact Module.finrank_linearMap F F U Y

/-- Cardinality of the affine space of projections from `E` onto `B`
(linear maps restricting to the identity on `B`). -/
lemma card_projections (E : Type*) [AddCommGroup E] [Module F E] [Module.Finite F E]
    (B : Submodule F E) :
    Nat.card { f : E →ₗ[F] B // ∀ x : B, f x = x } =
      Nat.card F ^ ((finrank F E - finrank F B) * finrank F B) := by
  classical
  obtain ⟨Q0, hQ0⟩ := B.exists_isCompl
  let f0 : E →ₗ[F] B := B.projectionOnto Q0 hQ0
  have hf0 : ∀ x : B, f0 x = x := fun x => B.projectionOnto_apply_left hQ0 x
  -- `f ↦ f - f0` identifies projections with maps E → B vanishing on B,
  -- i.e. maps (E ⧸ B) → B.
  have e : { f : E →ₗ[F] B // ∀ x : B, f x = x } ≃ ((E ⧸ B) →ₗ[F] B) :=
  { toFun := fun f =>
      B.liftQ (f.1 - f0) (by
        intro x hx
        rw [LinearMap.mem_ker]
        simp only [LinearMap.sub_apply]
        rw [f.2 ⟨x, hx⟩, hf0 ⟨x, hx⟩, sub_self])
    invFun := fun h => ⟨f0 + h.comp B.mkQ, by
      intro x
      rw [LinearMap.add_apply, LinearMap.comp_apply, hf0 x]
      have hx : B.mkQ (x : E) = 0 := (Submodule.Quotient.mk_eq_zero B).2 x.2
      rw [hx, map_zero, add_zero]⟩
    left_inv := fun f => by
      apply Subtype.ext
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.liftQ_apply, LinearMap.sub_apply]
      abel
    right_inv := fun h => by
      refine LinearMap.ext fun x => ?_
      induction x using Submodule.Quotient.induction_on with
      | H z =>
        simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.liftQ_apply, LinearMap.sub_apply]
        abel }
  rw [Nat.card_congr e, card_linearMap]
  congr 2
  exact Submodule.finrank_quotient B

/-- Cardinality of the set of complements of `B` in `E`. -/
lemma card_compl (E : Type*) [AddCommGroup E] [Module F E] [Module.Finite F E]
    (B : Submodule F E) :
    Nat.card { Q : Submodule F E // IsCompl B Q } =
      Nat.card F ^ ((finrank F E - finrank F B) * finrank F B) := by
  classical
  rw [← card_projections E B]
  exact Nat.card_congr (B.isComplEquivProj)

/-! ### Counting subspaces of a given dimension (Gaussian binomials) -/

/-- `gaussBinom n w` is the number of `w`-dimensional subspaces of `F^n`:
the Gaussian binomial coefficient `{n \brack w}_q`, where `q = |F|`. -/
private noncomputable def gaussBinom (n w : ℕ) : ℕ :=
  Nat.card { W : Submodule F (Fin n → F) // finrank F W = w }

/-- Counting subspaces of an arbitrary finite-dimensional space via a linear
equivalence with a coordinate space. -/
lemma card_subspaces_eq_gaussBinom {n : ℕ} {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (h : finrank F V = n) (w : ℕ) :
    Nat.card { W : Submodule F V // finrank F W = w } = gaussBinom (F := F) n w := by
  classical
  let e : V ≃ₗ[F] (Fin n → F) :=
    LinearEquiv.ofFinrankEq V (Fin n → F) (by
      rw [h]
      simp)
  refine Nat.card_congr ?_
  exact
  { toFun := fun W =>
      ⟨W.1.map (e : V →ₗ[F] (Fin n → F)), by
        rw [LinearEquiv.finrank_map_eq, W.2]⟩
    invFun := fun U =>
      ⟨U.1.comap (e : V →ₗ[F] (Fin n → F)), by
        have hcomp : U.1.comap (e : V →ₗ[F] (Fin n → F)) =
            U.1.map (e.symm : (Fin n → F) →ₗ[F] V) := by
          ext x
          simp [Submodule.mem_comap]
        rw [hcomp, LinearEquiv.finrank_map_eq e.symm, U.2]⟩
    left_inv := fun W => by
      apply Subtype.ext
      ext x
      simp [Submodule.mem_comap]
    right_inv := fun U => by
      apply Subtype.ext
      ext y
      simp [Submodule.mem_comap] }

/-- Cardinality formula for subspaces in terms of the Gaussian binomial:
`#{w-dim subspaces of V} * |GL_w(F)| = #LI w-tuples in V`. -/
lemma card_linearIndependent_eq_gaussBinom (n w : ℕ) :
    Nat.card {s : Fin w → (Fin n → F) // LinearIndependent F s} =
      gaussBinom (F := F) n w *
        ∏ i : Fin w, (Nat.card F ^ w - Nat.card F ^ (i : ℕ)) := by
  classical
  let V := Fin n → F
  let LI := {s : Fin w → V // LinearIndependent F s}
  let S := {W : Submodule F V // finrank F W = w}
  let Fib := fun W : S => {b : Fin w → ↥W.1 // LinearIndependent F b}
  haveI : Fintype LI := by dsimp [LI, V]; infer_instance
  haveI : Fintype S := by dsimp [S, V]; infer_instance
  haveI : ∀ W : S, Fintype (Fib W) := by
    intro W; dsimp [Fib]; infer_instance
  -- Send a linearly independent `w`-tuple to its span.
  let f : LI → S := fun s =>
    let W : Submodule F V := Submodule.span F (Set.range s.1)
    have hWfin : finrank F W = w := by
      rw [finrank_span_eq_card s.2]
      simp
    ⟨W, hWfin⟩
  -- The fiber over `W` is the set of bases of `W`.
  have hfiber : ∀ W : S, Fintype.card {s : LI // f s = W} = Fintype.card (Fib W) := by
    intro W
    refine Fintype.card_congr ?_
    exact
    { toFun := fun s =>
        have hspan : Submodule.span F (Set.range s.1.1) = W.1 :=
          congrArg Subtype.val s.2
        have hmem : ∀ i, s.1.1 i ∈ W.1 := by
          intro i
          have hsp : s.1.1 i ∈ Submodule.span F (Set.range s.1.1) :=
            Submodule.subset_span ⟨i, rfl⟩
          rwa [hspan] at hsp
        ⟨fun i => ⟨s.1.1 i, hmem i⟩, by
          refine LinearIndependent.of_comp (v := fun i => ⟨s.1.1 i, hmem i⟩)
            W.1.subtype ?_
          have hcomp : (W.1.subtype ∘ fun i => (⟨s.1.1 i, hmem i⟩ : ↥W.1)) = s.1.1 := by
            funext i
            rfl
          rw [hcomp]
          exact s.1.2⟩
      invFun := fun b =>
        ⟨⟨fun i => (b.1 i : V), by
            have hb : LinearIndependent F (W.1.subtype ∘ b.1) :=
              b.2.map' W.1.subtype (by simp)
            have hcomp : (W.1.subtype ∘ b.1) = fun i => (b.1 i : V) := by
              funext i
              rfl
            rwa [hcomp] at hb⟩, by
            apply Subtype.ext
            change Submodule.span F (Set.range (fun i => (b.1 i : V))) = W.1
            have hbspan : Submodule.span F (Set.range b.1) = ⊤ := by
              apply Submodule.eq_top_of_finrank_eq
              rw [finrank_span_eq_card b.2]
              simp [W.2]
            have hrange : Set.range (fun i => (b.1 i : V)) =
                W.1.subtype '' Set.range b.1 := by
              ext x
              simp
            rw [hrange, ← Submodule.map_span, hbspan, Submodule.map_top,
              Submodule.range_subtype]⟩
      left_inv := fun s => by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        rfl
      right_inv := fun b => by
        apply Subtype.ext
        funext i
        rfl }
  -- Count `LI` by summing fiber sizes.
  have hsum : Fintype.card LI = ∑ W : S, Fintype.card (Fib W) := by
    calc
      Fintype.card LI =
          ∑ W ∈ (Finset.univ : Finset S),
            ((Finset.univ : Finset LI).filter (fun s => f s = W)).card := by
        simpa using Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset LI)) (t := (Finset.univ : Finset S))
          (f := f) (fun s _ => Finset.mem_univ (f s))
      _ = ∑ W : S, Fintype.card (Fib W) := by
        refine Finset.sum_congr rfl ?_
        intro W hW
        rw [← hfiber W]
        exact (Fintype.card_subtype (fun s : LI => f s = W)).symm
  have hfib : ∀ W : S, Fintype.card (Fib W) =
      ∏ i : Fin w, (Nat.card F ^ w - Nat.card F ^ (i : ℕ)) := by
    intro W
    have hcard := card_linearIndependent (K := F) (V := ↥W.1) (k := w)
      (by simpa using W.2.ge)
    rw [← Nat.card_eq_fintype_card]
    simpa [Fib, W.2] using hcard
  have hS : Fintype.card S = gaussBinom (F := F) n w := by
    rw [gaussBinom, Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card]
  change Fintype.card LI = _
  rw [hsum]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hS]

/-- The standard product formula for the Gaussian binomial coefficient:
`{n \brack w}_q * ∏_{i<w} (q^w - q^i) = ∏_{i<w} (q^n - q^i)`. -/
lemma gaussBinom_mul_prod (n w : ℕ) (hw : w ≤ n) :
    gaussBinom (F := F) n w *
        ∏ i : Fin w, (Nat.card F ^ w - Nat.card F ^ (i : ℕ)) =
      ∏ i : Fin w, (Nat.card F ^ n - Nat.card F ^ (i : ℕ)) := by
  classical
  let V := Fin n → F
  have hV : finrank F V = n := by simp [V]
  have hcard := card_linearIndependent (K := F) (V := V) (k := w)
    (by simpa [hV] using hw)
  have hli : Nat.card {s : Fin w → V // LinearIndependent F s} =
      ∏ i : Fin w, (Nat.card F ^ n - Nat.card F ^ (i : ℕ)) := by
    simpa [V, hV, Nat.card_eq_fintype_card] using hcard
  rw [← hli]
  exact (card_linearIndependent_eq_gaussBinom n w).symm

/-- Rank-nullity for the quotient map `V → V ⧸ U` restricted to a subspace `W`:
`finrank (W.map U.mkQ) = finrank W - finrank W⊓U`. -/
lemma finrank_map_mkQ_of_inf {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (W U : Submodule F V) :
    finrank F (W.map U.mkQ) = finrank F W - finrank F ↥(W ⊓ U) := by
  classical
  let f : W →ₗ[F] (V ⧸ U) := U.mkQ.comp W.subtype
  have hrange : f.range = W.map U.mkQ := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, w.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  have hker : f.ker = (W ⊓ U).submoduleOf W := by
    ext w
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.submoduleOf, Submodule.mem_comap, Submodule.mem_inf, Submodule.coe_subtype]
    have hiff : (Submodule.Quotient.mk (w : V) : V ⧸ U) = 0 ↔ (w : V) ∈ U :=
      Submodule.Quotient.mk_eq_zero U
    rw [hiff]
    exact ⟨fun h => ⟨w.2, h⟩, fun h => h.2⟩
  have hkerfin : finrank F f.ker = finrank F ↥(W ⊓ U) := by
    rw [hker]
    exact (Submodule.submoduleOfEquivOfLe (p := W ⊓ U) (q := W) inf_le_left).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hkerfin] at hrn
  omega

/-- Finrank of `W0.submoduleOf U` equals finrank of `W0`. -/
lemma finrank_submoduleOf {V : Type*} [AddCommGroup V] [Module F V]
    (W0 U : Submodule F V) (h : W0 ≤ U) :
    finrank F ↥(W0.submoduleOf U) = finrank F ↥W0 :=
  (Submodule.submoduleOfEquivOfLe h).finrank_eq

section LayerCounts


variable {V : Type v} [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- The preimage under a quotient map preserves suprema of submodules. -/
lemma comap_mkQ_sup (A : Submodule F V) (Y Z : Submodule F (V ⧸ A)) :
    (Y ⊔ Z).comap A.mkQ = Y.comap A.mkQ ⊔ Z.comap A.mkQ := by
  apply le_antisymm
  · intro x hx
    change A.mkQ x ∈ Y ⊔ Z at hx
    rw [Submodule.mem_sup] at hx
    rw [Submodule.mem_sup]
    obtain ⟨y, hy, z, hz, hyz⟩ := hx
    obtain ⟨y0, rfl⟩ := Submodule.mkQ_surjective A y
    obtain ⟨z0, rfl⟩ := Submodule.mkQ_surjective A z
    have hker : x - y0 - z0 ∈ A := by
      rw [← Submodule.Quotient.mk_eq_zero (p := A)]
      change A.mkQ (x - y0 - z0) = 0
      rw [map_sub, map_sub, ← hyz]
      abel
    refine ⟨y0, hy, z0 + (x - y0 - z0), ?_, ?_⟩
    · rw [Submodule.mem_comap]
      change A.mkQ (z0 + (x - y0 - z0)) ∈ Z
      rw [map_add]
      have hq : A.mkQ (x - y0 - z0) = 0 := by
        rw [Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero A).2 hker
      rw [hq, add_zero]
      exact hz
    · abel
  · rw [sup_le_iff]
    constructor
    · exact Submodule.comap_mono le_sup_left
    · exact Submodule.comap_mono le_sup_right

/-- A subspace `W` with `W ⊓ A = W0` and `W ⊔ A = E'` corresponds to the
subspace `W / W0` of `E' / W0` disjoint from `A / W0` and summing to it. -/
private def fiberEquivY (A E' W0 : Submodule F V) (hAE' : A ≤ E') (hW0A : W0 ≤ A) :
    { W : Submodule F V // W ≤ E' ∧ W ⊓ A = W0 ∧ W ⊔ A = E' } ≃
    { Y : Submodule F (V ⧸ W0) //
      Y ≤ E'.map W0.mkQ ∧ Y ⊓ A.map W0.mkQ = ⊥ ∧
        Y ⊔ A.map W0.mkQ = E'.map W0.mkQ } := by
  classical
  have hW0E' : W0 ≤ E' := hW0A.trans hAE'
  refine
    { toFun := fun W =>
        ⟨W.1.map W0.mkQ, ?_, ?_, ?_⟩
      invFun := fun Y =>
        ⟨Y.1.comap W0.mkQ, ?_, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact Submodule.map_mono W.2.1
  · have hW0W : W0 ≤ W.1 := by
      calc W0 = W.1 ⊓ A := W.2.2.1.symm
        _ ≤ W.1 := inf_le_left
    apply Submodule.comap_injective_of_surjective (f := W0.mkQ)
      (Submodule.mkQ_surjective W0)
    rw [Submodule.comap_inf, Submodule.comap_bot, Submodule.ker_mkQ,
      Submodule.comap_map_mkQ, Submodule.comap_map_mkQ,
      sup_eq_right.mpr hW0W, sup_eq_right.mpr hW0A, W.2.2.1]
  · rw [← Submodule.map_sup, W.2.2.2]
  · -- W ≤ E'
    have hX : Submodule.comap W0.mkQ (E'.map W0.mkQ) = E' := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hW0E']
    exact (Submodule.comap_mono Y.2.1).trans (le_of_eq hX)
  · -- W ⊓ A = W0
    have hB : Submodule.comap W0.mkQ (A.map W0.mkQ) = A := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hW0A]
    calc
      (Y.1.comap W0.mkQ) ⊓ A
          = (Y.1.comap W0.mkQ) ⊓ (Submodule.comap W0.mkQ (A.map W0.mkQ)) :=
              by rw [hB]
      _ = Submodule.comap W0.mkQ (Y.1 ⊓ A.map W0.mkQ) :=
              (Submodule.comap_inf (Y.1) (A.map W0.mkQ) W0.mkQ).symm
      _ = Submodule.comap W0.mkQ ⊥ := by rw [Y.2.2.1]
      _ = W0 := by rw [Submodule.comap_bot, Submodule.ker_mkQ]
  · -- W ⊔ A = E'
    have hB : Submodule.comap W0.mkQ (A.map W0.mkQ) = A := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hW0A]
    have hsup : Y.1 ⊔ A.map W0.mkQ = (E').map W0.mkQ := Y.2.2.2
    calc
      (Y.1.comap W0.mkQ) ⊔ A
          = (Y.1.comap W0.mkQ) ⊔ (Submodule.comap W0.mkQ (A.map W0.mkQ)) :=
              by rw [hB]
      _ = Submodule.comap W0.mkQ (Y.1 ⊔ A.map W0.mkQ) :=
              (comap_mkQ_sup W0 Y.1 (A.map W0.mkQ)).symm
      _ = Submodule.comap W0.mkQ ((E').map W0.mkQ) := by rw [hsup]
      _ = E' := by rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hW0E']
  · -- left_inv
    intro W
    apply Subtype.ext
    change Submodule.comap W0.mkQ (Submodule.map W0.mkQ W.1) = W.1
    have hW0W : W0 ≤ W.1 := by
      calc W0 = W.1 ⊓ A := W.2.2.1.symm
        _ ≤ W.1 := inf_le_left
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hW0W]
  · -- right_inv
    intro Y
    apply Subtype.ext
    exact Submodule.map_comap_eq_self (by simp)

/-- Complements of a subspace correspond to subspaces disjoint from it and
summing to the whole space. -/
private def fiberEquivQ (A E' W0 : Submodule F V) (hAE' : A ≤ E') :
    { Y : Submodule F (V ⧸ W0) //
      Y ≤ E'.map W0.mkQ ∧ Y ⊓ A.map W0.mkQ = ⊥ ∧
        Y ⊔ A.map W0.mkQ = E'.map W0.mkQ } ≃
    { Q : Submodule F ↥(E'.map W0.mkQ) //
      IsCompl ((A.map W0.mkQ).submoduleOf (E'.map W0.mkQ)) Q } := by
  classical
  let X := E'.map W0.mkQ
  let Bf := A.map W0.mkQ
  have hBfX : Bf ≤ X := Submodule.map_mono hAE'
  let B := Bf.submoduleOf X
  have hB_eq : B = Bf.comap X.subtype := rfl
  refine
    { toFun := fun Y =>
        ⟨Y.1.submoduleOf X, ?_⟩
      invFun := fun Q =>
        ⟨Q.1.map X.subtype, Submodule.map_subtype_le X Q.1, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · -- IsCompl B (Y.submoduleOf X)
    constructor
    · rw [disjoint_iff]
      apply le_antisymm ?_ bot_le
      intro x hx
      rw [Submodule.mem_inf] at hx
      have hx1 : (x : V ⧸ W0) ∈ Bf := hx.1
      have hx2 : (x : V ⧸ W0) ∈ Y.1 := hx.2
      have hmem : (x : V ⧸ W0) ∈ Bf ⊓ Y.1 := ⟨hx1, hx2⟩
      rw [inf_comm, Y.2.2.1] at hmem
      exact Subtype.ext (by simpa using hmem)
    · rw [codisjoint_iff]
      apply le_antisymm le_top
      intro x hx
      have hmem : (x : V ⧸ W0) ∈ Bf ⊔ Y.1 := by
        rw [sup_comm, Y.2.2.2]
        exact x.2
      rw [Submodule.mem_sup] at hmem
      obtain ⟨b, hb, y, hy, hby⟩ := hmem
      let b' : ↥X := ⟨b, hBfX hb⟩
      let y' : ↥X := ⟨y, Y.2.1 hy⟩
      have hb' : b' ∈ B := hb
      have hy' : y' ∈ Y.1.submoduleOf X := hy
      rw [Submodule.mem_sup]
      refine ⟨b', hb', y', hy', ?_⟩
      apply Subtype.ext
      change b + y = (x : V ⧸ W0)
      exact hby
  · -- Y ⊓ Bf = ⊥ for Y = Q.map X.subtype
    have hYsub : (Q.1.map X.subtype) ⊓ Bf = ⊥ := by
      apply le_antisymm ?_ bot_le
      intro v hv
      rw [Submodule.mem_inf] at hv
      obtain ⟨hvY, hvB⟩ := hv
      rw [Submodule.mem_map] at hvY
      obtain ⟨q, hqQ, rfl⟩ := hvY
      have hqB : q ∈ B := hvB
      have hqbot : q ∈ (⊥ : Submodule F ↥X) := by
        have h : q ∈ B ⊓ Q.1 := ⟨hqB, hqQ⟩
        rw [disjoint_iff.mp Q.2.disjoint] at h
        exact h
      have hq0 : q = 0 := by simpa using hqbot
      change X.subtype q = 0
      rw [hq0]
      simp
    simpa [inf_comm] using hYsub
  · -- Y ⊔ Bf = X for Y = Q.map X.subtype
    have hYsup : Q.1.map X.subtype ⊔ Bf = X := by
      apply le_antisymm
      · exact sup_le (Submodule.map_subtype_le X Q.1) hBfX
      · intro v hv
        let x : ↥X := ⟨v, hv⟩
        have hx : x ∈ B ⊔ Q.1 := by
          rw [codisjoint_iff.mp Q.2.codisjoint]
          exact Submodule.mem_top
        rw [Submodule.mem_sup] at hx
        obtain ⟨b, hbB, q, hqQ, hbq⟩ := hx
        have hbBf : (b : V ⧸ W0) ∈ Bf := hbB
        have hqY : (q : V ⧸ W0) ∈ Q.1.map X.subtype := by
          rw [Submodule.mem_map]
          exact ⟨q, hqQ, rfl⟩
        rw [Submodule.mem_sup]
        refine ⟨(q : V ⧸ W0), hqY, (b : V ⧸ W0), hbBf, ?_⟩
        have hval : (b : V ⧸ W0) + (q : V ⧸ W0) = v := by
          simpa using congrArg Subtype.val hbq
        rw [add_comm]
        exact hval
    exact hYsup
  · -- left_inv
    intro Y
    apply Subtype.ext
    exact Submodule.map_comap_eq_self (by
      rw [Submodule.range_subtype]
      exact Y.2.1)
  · -- right_inv
    intro Q
    apply Subtype.ext
    exact Submodule.comap_map_eq_of_injective (show Function.Injective X.subtype from
      Subtype.val_injective) Q.1

/-- Number of subspaces `W ≤ E'` with `W ⊓ A = W0` and `W ⊔ A = E'`. -/
theorem card_fiber (A E' W0 : Submodule F V) (hAE' : A ≤ E') (hW0A : W0 ≤ A) :
    Nat.card { W : Submodule F V // W ≤ E' ∧ W ⊓ A = W0 ∧ W ⊔ A = E' }
      = Nat.card F ^
        ((finrank F ↥E' - finrank F ↥A) * (finrank F ↥A - finrank F ↥W0)) := by
  classical
  let X := E'.map W0.mkQ
  let Bf := A.map W0.mkQ
  have hBfX : Bf ≤ X := Submodule.map_mono hAE'
  let B := Bf.submoduleOf X
  have hW0E' : W0 ≤ E' := hW0A.trans hAE'
  have hXfin : finrank F ↥X = finrank F ↥E' - finrank F ↥W0 := by
    have h := finrank_map_mkQ_of_inf (F := F) E' W0
    rw [inf_eq_right.mpr hW0E'] at h
    exact h
  have hBfin : finrank F ↥B = finrank F ↥A - finrank F ↥W0 := by
    have h1 : finrank F ↥B = finrank F ↥Bf := by
      exact (Submodule.submoduleOfEquivOfLe hBfX).finrank_eq
    have h2 : finrank F ↥Bf = finrank F ↥A - finrank F ↥(A ⊓ W0) := by
      exact finrank_map_mkQ_of_inf (F := F) A W0
    rw [inf_eq_right.mpr hW0A] at h2
    rw [h1, h2]
  rw [Nat.card_congr (fiberEquivY A E' W0 hAE' hW0A)]
  rw [Nat.card_congr (fiberEquivQ A E' W0 hAE')]
  rw [card_compl ↥X B]
  congr 2
  have hW0A_fin : finrank F ↥W0 ≤ finrank F ↥A := Submodule.finrank_mono hW0A
  have hAE_fin : finrank F ↥A ≤ finrank F ↥E' := Submodule.finrank_mono hAE'
  rw [hXfin, hBfin]
  have hsub : (finrank F ↥E' - finrank F ↥W0) -
      (finrank F ↥A - finrank F ↥W0) = finrank F ↥E' - finrank F ↥A := by
    omega
  rw [hsub]

/-- Finrank of the preimage of a subspace under a quotient map. -/
lemma finrank_comap_mkQ (A : Submodule F V) (U : Submodule F (V ⧸ A)) :
    finrank F ↥(U.comap A.mkQ) = finrank F ↥U + finrank F ↥A := by
  have hmap : (U.comap A.mkQ).map A.mkQ = U :=
    Submodule.map_comap_eq_self (by simp)
  have hinf : (U.comap A.mkQ) ⊓ A = A :=
    inf_eq_right.mpr (Submodule.le_comap_mkQ A U)
  have h := finrank_map_mkQ_of_inf (F := F) (U.comap A.mkQ) A
  rw [hmap, hinf] at h
  have hle : finrank F ↥A ≤ finrank F ↥(U.comap A.mkQ) :=
    Submodule.finrank_mono (Submodule.le_comap_mkQ A U)
  omega

/-- Number of `w`-dimensional subspaces of `V` disjoint from a fixed subspace `A`. -/
lemma card_disjoint_subspaces (A : Submodule F V) (w : ℕ) :
    Nat.card { Q : Submodule F V // Q ⊓ A = ⊥ ∧ finrank F ↥Q = w }
      = gaussBinom (F := F) (finrank F V - finrank F ↥A) w *
        Nat.card F ^ (w * finrank F ↥A) := by
  classical
  haveI : Fintype V := Module.fintypeOfFintype (Module.finBasis F V)
  let S := { Q : Submodule F V // Q ⊓ A = ⊥ ∧ finrank F ↥Q = w }
  let Uspace := { U : Submodule F (V ⧸ A) // finrank F ↥U = w }
  let T : Uspace → Type _ := fun U =>
    { Q : Submodule F V // Q ≤ U.1.comap A.mkQ ∧ Q ⊓ A = ⊥ ∧
        Q ⊔ A = U.1.comap A.mkQ }
  let e : S ≃ Σ U : Uspace, T U :=
  { toFun := fun Q => by
      let U0 : Uspace := ⟨Q.1.map A.mkQ, by
        have h := finrank_map_mkQ_of_inf (F := F) Q.1 A
        rw [Q.2.1, finrank_bot F V] at h
        simpa [Q.2.2] using h⟩
      refine ⟨U0, ⟨Q.1, ?_, Q.2.1, ?_⟩⟩
      · change Q.1 ≤ (Q.1.map A.mkQ).comap A.mkQ
        exact Submodule.le_comap_map A.mkQ Q.1
      · change Q.1 ⊔ A = (Q.1.map A.mkQ).comap A.mkQ
        rw [sup_comm]
        exact (Submodule.comap_map_mkQ A Q.1).symm
    invFun := fun X => by
      obtain ⟨U, Q, hQsub, hQinf, hQsup⟩ := X
      refine ⟨Q, hQinf, ?_⟩
      have hsplit := Submodule.finrank_sup_add_finrank_inf_eq Q A
      rw [hQsup, hQinf, finrank_bot F V, add_zero] at hsplit
      have hEU : finrank F ↥(U.1.comap A.mkQ) =
          finrank F ↥U.1 + finrank F ↥A :=
        finrank_comap_mkQ (F := F) A U.1
      have hUfin : finrank F ↥U.1 = w := U.2
      rw [hUfin] at hEU
      omega
    left_inv := fun Q => by
      apply Subtype.ext
      rfl
    right_inv := fun X => by
      obtain ⟨U, Q, hQsub, hQinf, hQsup⟩ := X
      have hQfin : finrank F ↥Q = w := by
        have hsplit := Submodule.finrank_sup_add_finrank_inf_eq Q A
        rw [hQsup, hQinf, finrank_bot F V, add_zero] at hsplit
        have hEU : finrank F ↥(U.1.comap A.mkQ) =
            finrank F ↥U.1 + finrank F ↥A :=
          finrank_comap_mkQ (F := F) A U.1
        have hUfin : finrank F ↥U.1 = w := U.2
        rw [hUfin] at hEU
        omega
      let U0 : Uspace := ⟨Q.map A.mkQ, by
        have h := finrank_map_mkQ_of_inf (F := F) Q A
        rw [hQinf, finrank_bot F V] at h
        simpa [hQfin] using h⟩
      have hUmk : Q.map A.mkQ = U.1 := by
        have h1 : (U.1.comap A.mkQ).map A.mkQ = U.1 :=
          Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
        rw [← hQsup, Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq] at h1
        exact h1
      have hUeq : U0 = U := Subtype.ext hUmk
      subst hUeq
      apply Sigma.ext rfl
      apply heq_of_eq
      apply Subtype.ext
      rfl }
  have hSigma : Nat.card S = Nat.card (Σ U : Uspace, T U) :=
    Nat.card_congr e
  rw [hSigma, Nat.card_sigma]
  have hT : ∀ U : Uspace, Nat.card (T U) =
      Nat.card F ^ (w * finrank F ↥A) := by
    intro U
    have hEU : finrank F ↥(U.1.comap A.mkQ) =
        finrank F ↥U.1 + finrank F ↥A :=
      finrank_comap_mkQ (F := F) A U.1
    have hw : finrank F ↥(U.1.comap A.mkQ) - finrank F ↥A = w := by
      have hUfin : finrank F ↥U.1 = w := U.2
      rw [hEU, hUfin]
      omega
    rw [card_fiber A (U.1.comap A.mkQ) ⊥ (Submodule.le_comap_mkQ A U.1) bot_le]
    rw [finrank_bot F V, hw]
    simp
  simp_rw [hT]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hUcard : Fintype.card Uspace =
      gaussBinom (F := F) (finrank F V - finrank F ↥A) w := by
    rw [← Nat.card_eq_fintype_card]
    have hq : finrank F (V ⧸ A) = finrank F V - finrank F ↥A :=
      Submodule.finrank_quotient (R := F) A
    simpa [Uspace] using
      card_subspaces_eq_gaussBinom (F := F) (V := V ⧸ A) hq w
  rw [hUcard]

/-- Number of `w`-dimensional subspaces contained in a fixed subspace `U` and disjoint
from a fixed subspace `A ≤ U`. -/
lemma card_disjoint_subspaces_of_le (A U : Submodule F V) (hAU : A ≤ U) (w : ℕ) :
    Nat.card { Q : Submodule F V // Q ≤ U ∧ Q ⊓ A = ⊥ ∧ finrank F ↥Q = w }
      = gaussBinom (F := F) (finrank F ↥U - finrank F ↥A) w *
        Nat.card F ^ (w * finrank F ↥A) := by
  classical
  haveI : Fintype V := Module.fintypeOfFintype (Module.finBasis F V)
  let S := { Q : Submodule F V // Q ≤ U ∧ Q ⊓ A = ⊥ ∧ finrank F ↥Q = w }
  let U' := ↥U
  let A' : Submodule F U' := A.submoduleOf U
  let T := { R : Submodule F U' // R ⊓ A' = ⊥ ∧ finrank F ↥R = w }
  let e : S ≃ T :=
  { toFun := fun Q => by
      refine ⟨Q.1.comap U.subtype, ?_, ?_⟩
      · change Q.1.comap U.subtype ⊓ A.comap U.subtype = ⊥
        rw [← Submodule.comap_inf, Q.2.2.1, Submodule.comap_bot]
        exact LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective U)
      · have hQsub : Q.1 ≤ U := Q.2.1
        have hcomp : finrank F ↥(Q.1.comap U.subtype) = finrank F ↥Q.1 := by
          rw [show Q.1.comap U.subtype = Q.1.submoduleOf U from rfl]
          exact finrank_submoduleOf Q.1 U hQsub
        rw [hcomp]
        exact Q.2.2.2
    invFun := fun R => by
      refine ⟨R.1.map U.subtype, Submodule.map_subtype_le U R.1, ?_, ?_⟩
      · rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_inf] at hx
        obtain ⟨hxR, hxA⟩ := hx
        obtain ⟨y, hyR, rfl⟩ := hxR
        have hyA' : y ∈ A' := hxA
        have hybot : y ∈ (⊥ : Submodule F U') := by
          rw [← R.2.1]
          exact ⟨hyR, hyA'⟩
        rw [Submodule.mem_bot] at hybot ⊢
        exact congrArg Subtype.val hybot
      · rw [Submodule.finrank_map_subtype_eq]
        exact R.2.2
    left_inv := fun Q => by
      apply Subtype.ext
      change Submodule.map U.subtype (Q.1.comap U.subtype) = Q.1
      exact Submodule.map_comap_eq_self
        (by rw [Submodule.range_subtype]; exact Q.2.1)
    right_inv := fun R => by
      apply Subtype.ext
      change Submodule.comap U.subtype (R.1.map U.subtype) = R.1
      exact Submodule.comap_map_eq_of_injective
        (Submodule.subtype_injective U) R.1 }
  rw [Nat.card_congr e]
  have hA'fin : finrank F ↥A' = finrank F ↥A := finrank_submoduleOf A U hAU
  have h := card_disjoint_subspaces (F := F) (V := U') A' w
  simpa [T, A', U', hA'fin] using h

/-- Count of subspaces `K ≤ E'` with `K ⊓ A = W0` and `finrank K = finrank W0 + w`,
for `W0 ≤ A ≤ E'`. -/
lemma card_fiber_dim (A E' W0 : Submodule F V)
    (hAE' : A ≤ E') (hW0A : W0 ≤ A) (w : ℕ) :
    Nat.card { K : Submodule F V //
        K ≤ E' ∧ K ⊓ A = W0 ∧ finrank F ↥K = finrank F ↥W0 + w }
      = gaussBinom (F := F) (finrank F ↥E' - finrank F ↥A) w *
        Nat.card F ^ (w * (finrank F ↥A - finrank F ↥W0)) := by
  classical
  haveI : Fintype V := Module.fintypeOfFintype (Module.finBasis F V)
  have hW0E' : W0 ≤ E' := hW0A.trans hAE'
  let S := { K : Submodule F V // K ≤ E' ∧ K ⊓ A = W0 ∧
      finrank F ↥K = finrank F ↥W0 + w }
  let Vq := V ⧸ W0
  let Uq : Submodule F Vq := E'.map W0.mkQ
  let Aq : Submodule F Vq := A.map W0.mkQ
  have hAqUq : Aq ≤ Uq := Submodule.map_mono hAE'
  let T := { Q : Submodule F Vq // Q ≤ Uq ∧ Q ⊓ Aq = ⊥ ∧ finrank F ↥Q = w }
  let e : S ≃ T :=
  { toFun := fun K => by
      have hW0K : W0 ≤ K.1 := by
        have h : K.1 ⊓ A ≤ K.1 := inf_le_left
        rwa [K.2.2.1] at h
      refine ⟨K.1.map W0.mkQ, Submodule.map_mono K.2.1, ?_, ?_⟩
      · apply (Submodule.comap_injective_of_surjective
          (f := W0.mkQ) (Submodule.mkQ_surjective W0))
        rw [Submodule.comap_inf, Submodule.comap_map_mkQ, Submodule.comap_map_mkQ,
          sup_eq_right.mpr hW0K, sup_eq_right.mpr hW0A, K.2.2.1,
          Submodule.comap_bot, Submodule.ker_mkQ]
      · have hmap : finrank F ↥(K.1.map W0.mkQ) =
            finrank F ↥K.1 - finrank F ↥W0 := by
          have h := finrank_map_mkQ_of_inf (F := F) K.1 W0
          rw [inf_eq_right.mpr hW0K] at h
          exact h
        rw [hmap, K.2.2.2]
        exact Nat.add_sub_cancel_left _ _
    invFun := fun Q => by
      have hAK : A = Aq.comap W0.mkQ := by
        change A = (A.map W0.mkQ).comap W0.mkQ
        rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hW0A]
      refine ⟨Q.1.comap W0.mkQ, ?_, ?_, ?_⟩
      · calc Q.1.comap W0.mkQ ≤ Uq.comap W0.mkQ := Submodule.comap_mono Q.2.1
          _ = W0 ⊔ E' := Submodule.comap_map_mkQ W0 E'
          _ = E' := sup_eq_right.mpr hW0E'
      · rw [hAK, ← Submodule.comap_inf, Q.2.2.1,
          Submodule.comap_bot, Submodule.ker_mkQ]
      · rw [finrank_comap_mkQ (F := F) W0 Q.1, Q.2.2.2, add_comm]
    left_inv := fun K => by
      have hW0K : W0 ≤ K.1 := by
        have h : K.1 ⊓ A ≤ K.1 := inf_le_left
        rwa [K.2.2.1] at h
      apply Subtype.ext
      change (K.1.map W0.mkQ).comap W0.mkQ = K.1
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hW0K]
    right_inv := fun Q => by
      apply Subtype.ext
      change (Q.1.comap W0.mkQ).map W0.mkQ = Q.1
      exact Submodule.map_comap_eq_self
        (by rw [Submodule.range_mkQ]; exact le_top) }
  rw [Nat.card_congr e]
  have hUqfin : finrank F ↥Uq = finrank F ↥E' - finrank F ↥W0 := by
    have h := finrank_map_mkQ_of_inf (F := F) E' W0
    rw [inf_eq_right.mpr hW0E'] at h
    exact h
  have hAqfin : finrank F ↥Aq = finrank F ↥A - finrank F ↥W0 := by
    have h := finrank_map_mkQ_of_inf (F := F) A W0
    rw [inf_eq_right.mpr hW0A] at h
    exact h
  have hfin1 : finrank F ↥W0 ≤ finrank F ↥A := Submodule.finrank_mono hW0A
  have hfin2 : finrank F ↥A ≤ finrank F ↥E' := Submodule.finrank_mono hAE'
  have hsubdim : finrank F ↥Uq - finrank F ↥Aq =
      finrank F ↥E' - finrank F ↥A := by
    rw [hUqfin, hAqfin]
    omega
  have h := card_disjoint_subspaces_of_le (F := F) (V := Vq) Aq Uq hAqUq w
  rw [hsubdim, hAqfin] at h
  simpa [T, Uq, Aq] using h

/-- Formula (9): counting subspaces with prescribed intersection dimensions with an
increasing flag. -/
theorem card_subspaces_increasingFlag
    (L : ℕ) (flag : ℕ → Submodule F V) (m r : ℕ → ℕ)
    (hF0 : flag 0 = ⊥) (hFL : flag L = ⊤)
    (hFmono : ∀ s < L, flag s ≤ flag (s + 1))
    (hm : ∀ s < L, finrank F ↥(flag (s + 1)) - finrank F ↥(flag s) = m s)
    (hr0 : r 0 = 0)
    (hrmono : ∀ s < L, r s ≤ r (s + 1)) :
    Nat.card { W : Submodule F V // ∀ s ≤ L, finrank F ↥(W ⊓ flag s) = r s }
      = ∏ s ∈ Finset.range L,
          gaussBinom (F := F) (m s) (r (s + 1) - r s) *
            Nat.card F ^ ((r (s + 1) - r s) *
              (finrank F ↥(flag s) - r s)) := by
  classical
  haveI : Fintype V := Module.fintypeOfFintype (Module.finBasis F V)
  have hFchain : ∀ b ≤ L, ∀ a ≤ b, flag a ≤ flag b := by
    intro b hbL
    induction b with
    | zero =>
        intro a ha
        have : a = 0 := Nat.le_zero.mp ha
        subst this
        exact le_rfl
    | succ b ih =>
        intro a ha
        rcases Nat.eq_or_lt_of_le ha with rfl | hlt
        · exact le_rfl
        · have hbL' : b ≤ L := by omega
          have hbLt : b < L := by omega
          exact (ih hbL' a (Nat.le_of_lt_succ hlt)).trans (hFmono b hbLt)
  let S : ℕ → Type _ := fun t =>
    { K : Submodule F V // K ≤ flag t ∧
        ∀ s ≤ t, finrank F ↥(K ⊓ flag s) = r s }
  let T : ℕ → ℕ := fun t =>
    gaussBinom (F := F) (m t) (r (t + 1) - r t) *
      Nat.card F ^ ((r (t + 1) - r t) *
        (finrank F ↥(flag t) - r t))
  have hzero : Nat.card (S 0) = 1 := by
    let e0 : S 0 ≃ Unit :=
    { toFun := fun _ => Unit.unit
      invFun := fun _ =>
        ⟨⊥, by rw [hF0], by
          intro s hs
          have hs0 : s = 0 := Nat.le_zero.mp hs
          subst hs0
          rw [hF0, hr0]
          simp⟩
      left_inv := fun K => by
        apply Subtype.ext
        have hKle : K.1 ≤ (⊥ : Submodule F V) := by
          rw [← hF0]
          exact K.2.1
        exact (le_bot_iff.mp hKle).symm
      right_inv := fun u => by cases u; rfl }
    rw [Nat.card_congr e0]
    simp
  have hstep : ∀ t < L, Nat.card (S (t + 1)) = Nat.card (S t) * T t := by
    intro t htL
    have hFt : flag t ≤ flag (t + 1) := hFmono t htL
    have hrt : r t ≤ r (t + 1) := hrmono t htL
    let w := r (t + 1) - r t
    let Fib : S t → Type _ := fun K0 =>
      { K : Submodule F V // K ≤ flag (t + 1) ∧ K ⊓ flag t = K0.1 ∧
          finrank F ↥K = finrank F ↥K0.1 + w }
    let fwd : S (t + 1) → Σ K0 : S t, Fib K0 := fun K => by
      have hK0cond : ∀ s ≤ t,
          finrank F ↥((K.1 ⊓ flag t) ⊓ flag s) = r s := by
        intro s hs
        have hFsFt : flag s ≤ flag t :=
          hFchain t (Nat.le_of_lt htL) s hs
        have hinf : (K.1 ⊓ flag t) ⊓ flag s = K.1 ⊓ flag s := by
          rw [inf_assoc, inf_eq_right.mpr hFsFt]
        rw [hinf]
        exact K.2.2 s (Nat.le_succ_of_le hs)
      let K0 : S t := ⟨K.1 ⊓ flag t, inf_le_right, hK0cond⟩
      refine ⟨K0, ⟨K.1, K.2.1, rfl, ?_⟩⟩
      have hKdim : finrank F ↥K.1 = r (t + 1) := by
        have h := K.2.2 (t + 1) le_rfl
        rwa [inf_eq_left.mpr K.2.1] at h
      have hK0dim : finrank F ↥K0.1 = r t := by
        have h := K0.2.2 t le_rfl
        rwa [inf_eq_left.mpr K0.2.1] at h
      change finrank F ↥K.1 = finrank F ↥(K.1 ⊓ flag t) + w
      rw [hKdim, hK0dim]
      dsimp [w]
      omega
    let bwd : (Σ K0 : S t, Fib K0) → S (t + 1) := fun X => by
      obtain ⟨K0, K, hKle, hKinf, hKfin⟩ := X
      have hKcond : ∀ s ≤ t + 1, finrank F ↥(K ⊓ flag s) = r s := by
        intro s hs
        rcases Nat.lt_or_eq_of_le hs with hlt | heq
        · have hst : s ≤ t := Nat.le_of_lt_succ hlt
          have hFsFt : flag s ≤ flag t :=
            hFchain t (Nat.le_of_lt htL) s hst
          have hinf : K ⊓ flag s = K0.1 ⊓ flag s := by
            rw [← hKinf, inf_assoc, inf_eq_right.mpr hFsFt]
          rw [hinf]
          exact K0.2.2 s hst
        · rw [heq]
          have hK0dim : finrank F ↥K0.1 = r t := by
            have h := K0.2.2 t le_rfl
            rwa [inf_eq_left.mpr K0.2.1] at h
          have hfinK : finrank F ↥K = r (t + 1) := by
            rw [hKfin, hK0dim]
            dsimp [w]
            omega
          rw [inf_eq_left.mpr hKle, hfinK]
      exact ⟨K, hKle, hKcond⟩
    have hfib_heq : ∀ {A B : S t} (h : A = B) (a : Fib A) (b : Fib B),
        a.1 = b.1 → HEq a b := by
      intro A B h a b hval
      cases h
      apply heq_of_eq
      apply Subtype.ext
      exact hval
    have hfwd_bwd : ∀ X, fwd (bwd X) = X := by
      intro X
      obtain ⟨K0, K, hKle, hKinf, hKfin⟩ := X
      let Y : Σ K0 : S t, Fib K0 := ⟨K0, ⟨K, hKle, hKinf, hKfin⟩⟩
      have hfirst : (fwd (bwd Y)).1 = Y.1 := by
        apply Subtype.ext
        dsimp [fwd, bwd]
        exact hKinf
      have hval : (fwd (bwd Y)).2.1 = Y.2.1 := by
        dsimp [fwd, bwd]
      have hres : fwd (bwd Y) = Y :=
        Sigma.ext hfirst (hfib_heq hfirst (fwd (bwd Y)).2 Y.2 hval)
      exact hres
    have hbwd_fwd : ∀ K, bwd (fwd K) = K := by
      intro K
      dsimp [fwd, bwd]
    have hb : Nat.card (S (t + 1)) = Nat.card (Σ K0 : S t, Fib K0) :=
      Nat.card_congr
        { toFun := fwd
          invFun := bwd
          left_inv := hbwd_fwd
          right_inv := hfwd_bwd }
    rw [hb, Nat.card_sigma]
    have hFib : ∀ K0 : S t, Nat.card (Fib K0) = T t := by
      intro K0
      have hK0dim : finrank F ↥K0.1 = r t := by
        have h := K0.2.2 t le_rfl
        rwa [inf_eq_left.mpr K0.2.1] at h
      have h := card_fiber_dim (F := F) (V := V) (A := flag t)
        (E' := flag (t + 1)) (W0 := K0.1) hFt K0.2.1 w
      have hm' : finrank F ↥(flag (t + 1)) - finrank F ↥(flag t) = m t :=
        hm t htL
      have h := h
      rw [hm', hK0dim] at h
      simpa [Fib, T, w, hK0dim] using h
    simp_rw [hFib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
  have hkey : ∀ t, t ≤ L → Nat.card (S t) = ∏ s ∈ Finset.range t, T s := by
    intro t
    induction t with
    | zero =>
        intro ht
        rw [hzero]
        simp
    | succ t ih =>
        intro ht
        have htL : t < L := Nat.lt_of_succ_le ht
        rw [hstep t htL, ih (Nat.le_of_lt htL), Finset.prod_range_succ]
  let target := { W : Submodule F V // ∀ s ≤ L, finrank F ↥(W ⊓ flag s) = r s }
  have hcard : Nat.card target = Nat.card (S L) := by
    apply Nat.card_congr
    exact
      { toFun := fun W => ⟨W.1, by rw [hFL]; exact le_top, W.2⟩
        invFun := fun K => ⟨K.1, K.2.2⟩
        left_inv := fun W => by apply Subtype.ext; rfl
        right_inv := fun K => by apply Subtype.ext; rfl }
  rw [hcard, hkey L le_rfl]

/-- Formula (12): counting subspaces with prescribed intersection dimensions with a
decreasing flag. -/
theorem card_subspaces_decreasingFlag
    (L : ℕ) (flag : ℕ → Submodule F V) (m d : ℕ → ℕ)
    (hG0 : flag 0 = ⊤) (hGL : flag L = ⊥)
    (hGmono : ∀ s < L, flag (s + 1) ≤ flag s)
    (hm : ∀ s < L, finrank F ↥(flag s) - finrank F ↥(flag (s + 1)) = m s)
    (hdL : d L = 0)
    (hdmono : ∀ s < L, d (s + 1) ≤ d s) :
    Nat.card { K : Submodule F V // ∀ s ≤ L, finrank F ↥(K ⊓ flag s) = d s }
      = ∏ s ∈ Finset.range L,
          gaussBinom (F := F) (m s) (d s - d (s + 1)) *
            Nat.card F ^ ((d s - d (s + 1)) *
              (finrank F ↥(flag (s + 1)) - d (s + 1))) := by
  classical
  haveI : Fintype V := Module.fintypeOfFintype (Module.finBasis F V)
  have hGchain : ∀ b ≤ L, ∀ a ≤ b, flag b ≤ flag a := by
    intro b hbL
    induction b with
    | zero =>
        intro a ha
        have : a = 0 := Nat.le_zero.mp ha
        subst this
        exact le_rfl
    | succ b ih =>
        intro a ha
        rcases Nat.eq_or_lt_of_le ha with rfl | hlt
        · exact le_rfl
        · have hbL' : b ≤ L := by omega
          have hbLt : b < L := by omega
          have hle : flag (b + 1) ≤ flag b := hGmono b hbLt
          exact hle.trans (ih hbL' a (Nat.le_of_lt_succ hlt))
  let S : ℕ → Type _ := fun t =>
    { K : Submodule F V // K ≤ flag t ∧
        ∀ s, t ≤ s → s ≤ L → finrank F ↥(K ⊓ flag s) = d s }
  let T : ℕ → ℕ := fun t =>
    gaussBinom (F := F) (m t) (d t - d (t + 1)) *
      Nat.card F ^ ((d t - d (t + 1)) *
        (finrank F ↥(flag (t + 1)) - d (t + 1)))
  have hbase : Nat.card (S L) = 1 := by
    let eL : S L ≃ Unit :=
    { toFun := fun _ => Unit.unit
      invFun := fun _ =>
        ⟨⊥, by rw [hGL], by
          intro s hsL hsLeL
          have hs : s = L := le_antisymm hsLeL hsL
          subst hs
          rw [hGL, hdL]
          simp⟩
      left_inv := fun K => by
        apply Subtype.ext
        have hKle : K.1 ≤ (⊥ : Submodule F V) := by
          rw [← hGL]
          exact K.2.1
        exact (le_bot_iff.mp hKle).symm
      right_inv := fun u => by cases u; rfl }
    rw [Nat.card_congr eL]
    simp
  have hdown : ∀ t < L, Nat.card (S t) = T t * Nat.card (S (t + 1)) := by
    intro t htL
    have hGt : flag (t + 1) ≤ flag t := hGmono t htL
    have hdt : d (t + 1) ≤ d t := hdmono t htL
    have ht1L : t + 1 ≤ L := Nat.succ_le_of_lt htL
    let w := d t - d (t + 1)
    let Fib : S (t + 1) → Type _ := fun K0 =>
      { K : Submodule F V // K ≤ flag t ∧ K ⊓ flag (t + 1) = K0.1 ∧
          finrank F ↥K = finrank F ↥K0.1 + w }
    let fwd : S t → Σ K0 : S (t + 1), Fib K0 := fun K => by
      have hK0cond : ∀ s, t + 1 ≤ s → s ≤ L →
          finrank F ↥((K.1 ⊓ flag (t + 1)) ⊓ flag s) = d s := by
        intro s hst hsL
        have hFsG : flag s ≤ flag (t + 1) :=
          hGchain s hsL (t + 1) hst
        have hinf : (K.1 ⊓ flag (t + 1)) ⊓ flag s = K.1 ⊓ flag s := by
          rw [inf_assoc, inf_eq_right.mpr hFsG]
        rw [hinf]
        exact K.2.2 s (by omega) hsL
      let K0 : S (t + 1) := ⟨K.1 ⊓ flag (t + 1), inf_le_right, hK0cond⟩
      refine ⟨K0, ⟨K.1, K.2.1, rfl, ?_⟩⟩
      have hKdim : finrank F ↥K.1 = d t := by
        have h := K.2.2 t le_rfl (by omega)
        rwa [inf_eq_left.mpr K.2.1] at h
      have hK0dim : finrank F ↥K0.1 = d (t + 1) := by
        have h := K0.2.2 (t + 1) le_rfl ht1L
        rwa [inf_eq_left.mpr K0.2.1] at h
      change finrank F ↥K.1 = finrank F ↥(K.1 ⊓ flag (t + 1)) + w
      rw [hKdim, hK0dim]
      dsimp [w]
      omega
    let bwd : (Σ K0 : S (t + 1), Fib K0) → S t := fun X => by
      obtain ⟨K0, K, hKle, hKinf, hKfin⟩ := X
      have hKcond : ∀ s, t ≤ s → s ≤ L → finrank F ↥(K ⊓ flag s) = d s := by
        intro s hts hsL
        rcases Nat.eq_or_lt_of_le hts with heq | hlt
        · rw [← heq]
          have hK0dim : finrank F ↥K0.1 = d (t + 1) := by
            have h := K0.2.2 (t + 1) le_rfl ht1L
            rwa [inf_eq_left.mpr K0.2.1] at h
          have hfinK : finrank F ↥K = d t := by
            rw [hKfin, hK0dim]
            dsimp [w]
            omega
          rw [inf_eq_left.mpr hKle, hfinK]
        · have hst1 : t + 1 ≤ s := Nat.succ_le_of_lt hlt
          have hFsG : flag s ≤ flag (t + 1) :=
            hGchain s hsL (t + 1) hst1
          have hinf : K ⊓ flag s = K0.1 ⊓ flag s := by
            rw [← hKinf, inf_assoc, inf_eq_right.mpr hFsG]
          rw [hinf]
          exact K0.2.2 s hst1 hsL
      exact ⟨K, hKle, hKcond⟩
    have hfib_heq : ∀ {A B : S (t + 1)} (h : A = B) (a : Fib A) (b : Fib B),
        a.1 = b.1 → HEq a b := by
      intro A B h a b hval
      cases h
      apply heq_of_eq
      apply Subtype.ext
      exact hval
    have hfwd_bwd : ∀ X, fwd (bwd X) = X := by
      intro X
      obtain ⟨K0, K, hKle, hKinf, hKfin⟩ := X
      let Y : Σ K0 : S (t + 1), Fib K0 :=
        ⟨K0, ⟨K, hKle, hKinf, hKfin⟩⟩
      have hfirst : (fwd (bwd Y)).1 = Y.1 := by
        apply Subtype.ext
        dsimp [fwd, bwd]
        exact hKinf
      have hval : (fwd (bwd Y)).2.1 = Y.2.1 := by
        dsimp [fwd, bwd]
      have hres : fwd (bwd Y) = Y :=
        Sigma.ext hfirst (hfib_heq hfirst (fwd (bwd Y)).2 Y.2 hval)
      exact hres
    have hbwd_fwd : ∀ K, bwd (fwd K) = K := by
      intro K
      dsimp [fwd, bwd]
    have hb : Nat.card (S t) = Nat.card (Σ K0 : S (t + 1), Fib K0) :=
      Nat.card_congr
        { toFun := fwd
          invFun := bwd
          left_inv := hbwd_fwd
          right_inv := hfwd_bwd }
    rw [hb, Nat.card_sigma]
    have hFib : ∀ K0 : S (t + 1), Nat.card (Fib K0) = T t := by
      intro K0
      have hK0dim : finrank F ↥K0.1 = d (t + 1) := by
        have h := K0.2.2 (t + 1) le_rfl ht1L
        rwa [inf_eq_left.mpr K0.2.1] at h
      have h := card_fiber_dim (F := F) (V := V) (A := flag (t + 1))
        (E' := flag t) (W0 := K0.1) hGt K0.2.1 w
      have hm' : finrank F ↥(flag t) - finrank F ↥(flag (t + 1)) = m t :=
        hm t htL
      rw [hm', hK0dim] at h
      simpa [Fib, T, w, hK0dim] using h
    simp_rw [hFib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
    ring
  have hIco : ∀ t < L, Finset.Ico t L = insert t (Finset.Ico (t + 1) L) := by
    intro t htL
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hkey : ∀ t ≤ L, Nat.card (S t) = ∏ s ∈ Finset.Ico t L, T s := by
    intro t ht
    refine Nat.decreasingInduction' (m := t) (n := L) ?_ ht ?_
    · intro k hkL htk hk
      rw [hdown k hkL, hk]
      have hI := hIco k hkL
      rw [hI, Finset.prod_insert (by simp [Finset.mem_Ico])]
    · rw [hbase]
      simp
  let target := { K : Submodule F V // ∀ s ≤ L, finrank F ↥(K ⊓ flag s) = d s }
  have hcard : Nat.card target = Nat.card (S 0) := by
    apply Nat.card_congr
    exact
      { toFun := fun K => ⟨K.1, by rw [hG0]; exact le_top, fun s _ hsL => K.2 s hsL⟩
        invFun := fun K => ⟨K.1, fun s hsL => K.2.2 s (Nat.zero_le s) hsL⟩
        left_inv := fun K => by apply Subtype.ext; rfl
        right_inv := fun K => by apply Subtype.ext; rfl }
  rw [hcard, hkey 0 (Nat.zero_le L)]
  have hI0 : Finset.Ico 0 L = Finset.range L := by
    ext x
    simp [Finset.mem_range]
  rw [hI0]

end LayerCounts

section HallCountFormulas

/-- Prefix sum of a `Fin L`-indexed family before index `i`:
`prefixLayer f i = ∑_{j < i} f j`. -/
private def prefixLayer {L : ℕ} (f : Fin L → ℕ) (i : Fin L) : ℕ :=
  ∑ j : Fin L, if (j : ℕ) < (i : ℕ) then f j else 0

/-- Suffix sum of a `Fin L`-indexed family strictly after index `i`:
`suffixLayer f i = ∑_{j > i} f j`. -/
private def suffixLayer {L : ℕ} (f : Fin L → ℕ) (i : Fin L) : ℕ :=
  ∑ j : Fin L, if (i : ℕ) < (j : ℕ) then f j else 0

/-- Fixed-increment Hall product, formula (9) for an increasing flag.
The index `i : Fin L` represents the layer `s = i + 1`, with `m i = m_s`
and `w i = w_s = r_s - r_{s-1}`; the exponent is
`w_s * (dim F_{s-1} - r_{s-1})`. -/
private noncomputable def hallQuotientTerm {L : ℕ} (m w : Fin L → ℕ) : ℕ :=
  ∏ i : Fin L,
    gaussBinom (F := F) (m i) (w i) *
      Nat.card F ^ (w i * (prefixLayer m i - prefixLayer w i))

/-- Fixed-increment Hall product, formula (12) for a decreasing flag.
The index `i : Fin L` represents the layer `s = i + 1`, with `m i = m_s`
and `a i = a_s = d_{s-1} - d_s`; the exponent is
`a_s * (dim G_s - d_s)`. -/
private noncomputable def hallSubmoduleTerm {L : ℕ} (m a : Fin L → ℕ) : ℕ :=
  ∏ i : Fin L,
    gaussBinom (F := F) (m i) (a i) *
      Nat.card F ^ (a i * (suffixLayer m i - suffixLayer a i))

/-- Sum of (9) over all admissible increment sequences `0 ≤ w_s ≤ m_s`
having total `∑ w_s = N` (e.g. `N = k - ℓ` for quotient type `1^ℓ`). -/
private noncomputable def hallQuotientSum (L : ℕ) (m : Fin L → ℕ) (N : ℕ) : ℕ :=
  ∑ w ∈ Fintype.piFinset (fun i : Fin L => Finset.range (m i + 1)),
    if (∑ i : Fin L, w i = N) then hallQuotientTerm (F := F) m w else 0

/-- Sum of (12) over all admissible increment sequences `0 ≤ a_s ≤ m_s`
having total `∑ a_s = ℓ` (i.e. `K` has dimension `ℓ`). -/
private noncomputable def hallSubmoduleSum (L : ℕ) (m : Fin L → ℕ) (ell : ℕ) : ℕ :=
  ∑ a ∈ Fintype.piFinset (fun i : Fin L => Finset.range (m i + 1)),
    if (∑ i : Fin L, a i = ell) then hallSubmoduleTerm (F := F) m a else 0

/-- Sum of (9) over all admissible increment sequences `0 ≤ w_s ≤ m_s`
(no total-dimension constraint). -/
private noncomputable def hallQuotientAll (L : ℕ) (m : Fin L → ℕ) : ℕ :=
  ∑ w ∈ Fintype.piFinset (fun i : Fin L => Finset.range (m i + 1)),
    hallQuotientTerm (F := F) m w

/-- Sum of (12) over all admissible increment sequences `0 ≤ a_s ≤ m_s`
(no total-dimension constraint). -/
private noncomputable def hallSubmoduleAll (L : ℕ) (m : Fin L → ℕ) : ℕ :=
  ∑ a ∈ Fintype.piFinset (fun i : Fin L => Finset.range (m i + 1)),
    hallSubmoduleTerm (F := F) m a

/-- Conjugate partition dimensions from layer multiplicities:
`lambdaPrimeFromLayers m s = λ'_s = #{parts ≥ s}`
(with `m i` representing `m_{i+1}`). -/
private def lambdaPrimeFromLayers {L : ℕ} (m : Fin L → ℕ) (s : ℕ) : ℕ :=
  ∑ i : Fin L, if s ≤ (i : ℕ) + 1 then m i else 0

/-- The increasing-flag increments `w_s = μ'_s - λ'_{s+1}`
from formula (8), indexed by `i : Fin L` representing `s = i + 1`. -/
private def quotientIncrementsFromMuPrime {L : ℕ} (m muPrime : Fin L → ℕ) (i : Fin L) : ℕ :=
  muPrime i - lambdaPrimeFromLayers m ((i : ℕ) + 2)

/-- The decreasing-flag increments `a_s = λ'_s - μ'_s`
from formula (11), indexed by `i : Fin L` representing `s = i + 1`. -/
private def submoduleIncrementsFromMuPrime {L : ℕ} (m muPrime : Fin L → ℕ) (i : Fin L) : ℕ :=
  lambdaPrimeFromLayers m ((i : ℕ) + 1) - muPrime i

/-- Pure-Nat Hall number `H_{μ,1^ℓ}^λ` for fixed `μ` and increasing flag,
in terms of conjugate parts `muPrime i = μ'_{i+1}` and layer dimensions
`m i = m_{i+1}`. -/
private noncomputable def hallQuotientFromMuPrime {L : ℕ} (m muPrime : Fin L → ℕ) : ℕ :=
  hallQuotientTerm (F := F) m (quotientIncrementsFromMuPrime m muPrime)

/-- Pure-Nat Hall number `H_{1^ℓ,μ}^λ` for fixed `μ` and decreasing flag,
in terms of conjugate parts `muPrime i = μ'_{i+1}` and layer dimensions
`m i = m_{i+1}`. -/
private noncomputable def hallSubmoduleFromMuPrime {L : ℕ} (m muPrime : Fin L → ℕ) : ℕ :=
  hallSubmoduleTerm (F := F) m (submoduleIncrementsFromMuPrime m muPrime)

end HallCountFormulas

end H3Hall

open scoped BigOperators
open Module


/-!
# H3: End/Aut cardinalities of cyclic products over a DVR

Formalization of equations (4) and (7) in the proof of `mo-487945.R1.H3`.

The helper lemmas `DVRQuot`, `card_DVRQuot`, `killed`, `homEquivKilled`,
`card_killed_le/ge`, `card_hom_DVRQuot` are newly written Lean here, based on
sunidhiashtekar’s 2026-12-07 brief notes and reductions/mo-487945.R1.lean in
PR #224376 for the companion/torsor and Hall-sum strategy, with the
residue-field cardinal written as `q = Nat.card (R ⧸ Ideal.span {ϖ})`.
-/

namespace H3Aut


variable {R : Type u} [CommRing R]

/-- The cyclic quotient `R ⧸ (ϖ^m)`. -/
private abbrev DVRQuot (π : R) (m : ℕ) : Type u :=
  R ⧸ Ideal.span ({π ^ m} : Set R)

section DVR

variable [IsDomain R] [IsDiscreteValuationRing R]

lemma card_DVRQuot (π : R) (hπ : Irreducible π) (n : ℕ) :
    Nat.card (DVRQuot π n) = (Nat.card (DVRQuot π 1)) ^ n := by
  classical
  let P : Ideal R := Ideal.span ({π} : Set R)
  have hPprime : P.IsPrime := by
    dsimp only [P]
    rw [← hπ.maximalIdeal_eq]
    exact (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  haveI : Fact P.IsPrime := ⟨hPprime⟩
  have hPne : P ≠ ⊥ := by
    intro h
    have : π ∈ (⊥ : Ideal R) := by
      rw [← h]
      exact Ideal.mem_span_singleton_self π
    exact hπ.ne_zero (Ideal.mem_bot.mp this)
  calc Nat.card (DVRQuot π n)
      = Nat.card (R ⧸ P ^ n) := by
        dsimp only [DVRQuot, P]
        rw [Ideal.span_singleton_pow]
    _ = Submodule.cardQuot (P ^ n) := (Submodule.cardQuot_apply _).symm
    _ = Submodule.cardQuot P ^ n := cardQuot_pow_of_prime hPne
    _ = Nat.card (R ⧸ P) ^ n := by rw [Submodule.cardQuot_apply]
    _ = Nat.card (DVRQuot π 1) ^ n := by
        congr 1
        dsimp only [DVRQuot, P]
        simp

lemma finite_DVRQuot (π : R) (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] (n : ℕ) : Finite (DVRQuot π n) := by
  have hn : 0 < Nat.card (DVRQuot π n) := by
    rw [card_DVRQuot π hπ n]
    haveI : Nonempty (DVRQuot π 1) := ⟨0⟩
    exact pow_pos (Nat.card_pos (α := DVRQuot π 1)) n
  exact (Nat.card_pos_iff.mp hn).2

lemma pow_smul_DVRQuot_eq_zero (π : R) (m : ℕ) (x : DVRQuot π m) :
    (π ^ m) • x = 0 := by
  induction x using Quotient.inductionOn' with
  | h r =>
    change (π ^ m) • (Submodule.Quotient.mk r : DVRQuot π m) = 0
    rw [← Submodule.Quotient.mk_smul]
    rw [Submodule.Quotient.mk_eq_zero]
    rw [Ideal.mem_span_singleton]
    exact ⟨r, rfl⟩

lemma pow_smul_DVRQuot_eq_zero_of_le (π : R) {a b : ℕ} (h : b ≤ a)
    (x : DVRQuot π b) : (π ^ a) • x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm (π ^ b) (π ^ d), mul_smul]
  rw [pow_smul_DVRQuot_eq_zero π b x, smul_zero]

section Killed

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The `π^a`-torsion submodule of `M`. -/
private def killed (π : R) (a : ℕ) : Submodule R M :=
  LinearMap.ker ((π ^ a) • (LinearMap.id : M →ₗ[R] M))

lemma killed_apply (π : R) (a : ℕ) (m : killed (M := M) π a) :
    (π ^ a) • (m : M) = 0 := by
  have hm : ((π ^ a) • (LinearMap.id : M →ₗ[R] M)) (m : M) = 0 := m.2
  simpa using hm

private noncomputable def homEquivKilled (π : R) (a : ℕ) :
    (DVRQuot π a →ₗ[R] M) ≃ₗ[R] killed (M := M) π a where
  toFun f := ⟨f 1, by
    rw [killed, LinearMap.mem_ker]
    rw [LinearMap.smul_apply, LinearMap.id_apply, ← f.map_smul]
    have h : (π ^ a) • (1 : DVRQuot π a) = 0 := by
      change (π ^ a) • (Submodule.Quotient.mk (1 : R) : DVRQuot π a) = 0
      rw [← Submodule.Quotient.mk_smul]
      rw [Submodule.Quotient.mk_eq_zero]
      simpa using Submodule.mem_span_singleton_self (R := R) (π ^ a)
    rw [h, map_zero]⟩
  invFun m :=
    Submodule.liftQ (Ideal.span {π ^ a} : Submodule R R)
      (LinearMap.toSpanSingleton R M (m : M)) (by
        intro x hx
        rw [LinearMap.mem_ker]
        rw [Ideal.mem_span_singleton] at hx
        obtain ⟨y, rfl⟩ := hx
        rw [LinearMap.toSpanSingleton_apply]
        rw [mul_comm (π ^ a) y, mul_smul]
        rw [killed_apply π a m, smul_zero])
  map_add' f g := by
    ext
    simp
  map_smul' c f := by
    ext
    simp
  left_inv f := by
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on (p := (Ideal.span {π ^ a} : Submodule R R)) x (fun y => ?_)
    dsimp only
    rw [Submodule.liftQ_apply]
    change y • f 1 = f (Submodule.Quotient.mk y)
    have hy : (Submodule.Quotient.mk y : DVRQuot π a)
        = y • (Submodule.Quotient.mk (1 : R)) := by
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      simp
    rw [hy, f.map_smul]
    rfl
  right_inv m := by
    ext
    dsimp only
    change (Submodule.liftQ (Ideal.span {π ^ a} : Submodule R R)
      (LinearMap.toSpanSingleton R M (m : M)) _) (Submodule.Quotient.mk (1 : R)) = (m : M)
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
    simp

lemma card_killed_le (π : R) (hπ : Irreducible π) {a b : ℕ} (hab : a ≤ b) :
    Nat.card (killed (M := DVRQuot π b) π a) = (Nat.card (DVRQuot π 1)) ^ a := by
  set k := b - a with hk_def
  have hbk : b = a + k := (Nat.add_sub_of_le hab).symm
  let Q := DVRQuot π b
  let g : R →ₗ[R] Q := LinearMap.toSpanSingleton R Q (Submodule.Quotient.mk (π ^ k))
  have hg_apply (x : R) : g x = (Submodule.Quotient.mk (x * (π ^ k)) : Q) := by
    rw [LinearMap.toSpanSingleton_apply]
    change x • (Submodule.Quotient.mk (π ^ k) : Q) = _
    rw [← Submodule.Quotient.mk_smul]
    simp [smul_eq_mul]
  have hpowk : π ^ k ≠ 0 := pow_ne_zero k hπ.ne_zero
  have hpowa : π ^ a ≠ 0 := pow_ne_zero a hπ.ne_zero
  have hker : g.ker = (Ideal.span {π ^ a} : Submodule R R) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, hg_apply, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton] at hx
      obtain ⟨t, ht⟩ := hx
      rw [hbk, pow_add] at ht
      have hxt : x * π ^ k = (π ^ a * t) * π ^ k := by
        rw [show π ^ a * t * π ^ k = π ^ a * π ^ k * t by ring, ht]
      have hx' : x = π ^ a * t := mul_right_cancel₀ hpowk hxt
      rw [Ideal.mem_span_singleton]
      exact ⟨t, hx'⟩
    · intro x hx
      rw [LinearMap.mem_ker, hg_apply]
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨t, rfl⟩ := hx
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      refine ⟨t, ?_⟩
      rw [hbk, pow_add]
      ring
  have hrange : g.range = killed (M := Q) π a := by
    apply le_antisymm
    · rintro z ⟨x, rfl⟩
      rw [killed, LinearMap.mem_ker]
      rw [LinearMap.smul_apply, LinearMap.id_apply, hg_apply, ← Submodule.Quotient.mk_smul]
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      refine ⟨x, ?_⟩
      rw [hbk, pow_add, smul_eq_mul]
      ring
    · intro z hz
      rw [LinearMap.mem_range]
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (p := (Ideal.span {π ^ b} : Submodule R R)) z
      have hz' : (π ^ a) • (Submodule.Quotient.mk x : Q) = 0 := by
        rw [killed, LinearMap.mem_ker] at hz
        rw [LinearMap.smul_apply, LinearMap.id_apply] at hz
        exact hz
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton] at hz'
      obtain ⟨t, ht⟩ := hz'
      rw [hbk, pow_add, smul_eq_mul] at ht
      have hx' : x = π ^ k * t := by
        apply mul_left_cancel₀ hpowa
        rw [ht]
        ring
      refine ⟨t, ?_⟩
      rw [hg_apply, mul_comm t (π ^ k), ← hx']
  calc Nat.card (killed (M := Q) π a)
      = Nat.card g.range := by rw [hrange]
    _ = Nat.card (R ⧸ g.ker) :=
        (Nat.card_congr (LinearMap.quotKerEquivRange g).toEquiv).symm
    _ = Nat.card (DVRQuot π a) := by rw [hker]
    _ = (Nat.card (DVRQuot π 1)) ^ a := card_DVRQuot π hπ a

lemma killed_eq_top_of_le (π : R) {a b : ℕ} (h : b ≤ a) :
    killed (M := DVRQuot π b) π a = ⊤ := by
  apply le_antisymm le_top
  intro z _
  change ((π ^ a) • (LinearMap.id : DVRQuot π b →ₗ[R] DVRQuot π b)) z = 0
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  exact pow_smul_DVRQuot_eq_zero_of_le π h z

lemma card_killed_ge (π : R) (hπ : Irreducible π) {a b : ℕ} (hba : b ≤ a) :
    Nat.card (killed (M := DVRQuot π b) π a) = (Nat.card (DVRQuot π 1)) ^ b := by
  rw [killed_eq_top_of_le π hba]
  rw [Nat.card_congr (Submodule.topEquiv (R := R) (M := DVRQuot π b)).toEquiv]
  exact card_DVRQuot π hπ b

lemma card_hom_DVRQuot (π : R) (hπ : Irreducible π) (a b : ℕ) :
    Nat.card (DVRQuot π a →ₗ[R] DVRQuot π b) =
      (Nat.card (DVRQuot π 1)) ^ min a b := by
  rw [Nat.card_congr (homEquivKilled (M := DVRQuot π b) π a).toEquiv]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact card_killed_le π hπ hab
  · rw [min_eq_right hba]
    exact card_killed_ge π hπ hba

end Killed

/-! ### Equation (4): cardinality of `End_R` -/

/-- The product module `∏ᵢ R ⧸ (ϖ ^ mᵢ)`. -/
private noncomputable abbrev CyclicProd (π : R) {n : ℕ} (m : Fin n → ℕ) : Type u :=
  (i : Fin n) → DVRQuot π (m i)

lemma finite_cyclicProd (π : R) (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] {n : ℕ} (m : Fin n → ℕ) :
    Finite (CyclicProd π m) := by
  haveI : ∀ i : Fin n, Finite (DVRQuot π (m i)) :=
    fun i => finite_DVRQuot π hπ (m i)
  infer_instance

/-- Entries of an endomorphism of a finite product of cyclic modules. -/
private noncomputable def endEntryEquiv (π : R) {n : ℕ} (m : Fin n → ℕ) :
    Module.End R (CyclicProd π m) ≃
      ((i : Fin n) → (j : Fin n) → (DVRQuot π (m j) →ₗ[R] DVRQuot π (m i))) := by
  classical
  -- `End (Π i, M i) ≃ Π i, End-to-component (Π j, M j) ≃ Π i, Π j, Hom (M j) (M i)`
  exact (LinearEquiv.linearMapPi (R := R) (S := R) (M₂ := CyclicProd π m)
      (φ := fun i => DVRQuot π (m i))).symm.toEquiv |>.trans <|
    (Equiv.piCongrRight fun i =>
      (LinearMap.lsum R (fun j : Fin n => DVRQuot π (m j)) R).symm.toEquiv)

/-- Equation (4) of the paper: `#End_R(M_m) = q^(∑ᵢ∑ⱼ min(mᵢ,mⱼ))`. -/
theorem card_end_cyclicProd (π : R) (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] {n : ℕ} (m : Fin n → ℕ) :
    Nat.card (Module.End R (CyclicProd π m)) =
      (Nat.card (DVRQuot π 1)) ^
        (∑ i : Fin n, ∑ j : Fin n, min (m i) (m j)) := by
  classical
  let q := Nat.card (DVRQuot π 1)
  haveI hfin : Finite (CyclicProd π m) := finite_cyclicProd π hπ m
  rw [Nat.card_congr (endEntryEquiv π m)]
  rw [Nat.card_pi]
  -- Each inner product over `j` can be rewritten.
  calc (∏ i : Fin n, Nat.card ((j : Fin n) → (DVRQuot π (m j) →ₗ[R] DVRQuot π (m i))))
      = ∏ i : Fin n, ∏ j : Fin n,
          Nat.card (DVRQuot π (m j) →ₗ[R] DVRQuot π (m i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Nat.card_pi]
    _ = ∏ i : Fin n, ∏ j : Fin n, q ^ min (m j) (m i) := by
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        exact card_hom_DVRQuot π hπ (m j) (m i)
    _ = ∏ i : Fin n, q ^ (∑ j : Fin n, min (m j) (m i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]
    _ = q ^ (∑ i : Fin n, ∑ j : Fin n, min (m j) (m i)) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = q ^ (∑ i : Fin n, ∑ j : Fin n, min (m i) (m j)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact min_comm (m j) (m i)

end DVR

/-! ### Reduction modulo `π` on cyclic quotients -/

section RedQuot

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- The canonical projection `R ⧸ (π^a) → R ⧸ (π) = k`, for `a ≥ 1`. -/
private noncomputable def redQuot (π : R) {a : ℕ} (ha : 1 ≤ a) :
    DVRQuot π a →ₗ[R] DVRQuot π 1 :=
  Submodule.liftQ (Ideal.span ({π ^ a} : Set R))
    (LinearMap.toSpanSingleton R (DVRQuot π 1)
      (Submodule.Quotient.mk (1 : R))) (by
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        rw [Ideal.mem_span_singleton] at hx
        obtain ⟨t, ht⟩ := hx
        rw [ht]
        change (π ^ a * t) • (Submodule.Quotient.mk (1 : R) : DVRQuot π 1) = 0
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
          Ideal.mem_span_singleton]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
        refine ⟨t * π ^ d, ?_⟩
        rw [pow_add]
        ring)

@[simp] lemma redQuot_mk (π : R) {a : ℕ} (ha : 1 ≤ a) (r : R) :
    redQuot π ha (Submodule.Quotient.mk r : DVRQuot π a) =
      (Submodule.Quotient.mk r : DVRQuot π 1) := by
  unfold redQuot
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
  change r • (Submodule.Quotient.mk (1 : R) : DVRQuot π 1) = _
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  simp

lemma redQuot_surjective (π : R) {a : ℕ} (ha : 1 ≤ a) :
    Function.Surjective (redQuot π ha) := by
  intro c
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := (Ideal.span ({π ^ 1} : Set R) : Submodule R R)) c
  exact ⟨Submodule.Quotient.mk r, redQuot_mk π ha r⟩

lemma pi_smul_eq_zero_DVRQuot_one (π : R) (c : DVRQuot π 1) : π • c = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := (Ideal.span ({π ^ 1} : Set R) : Submodule R R)) c
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton]
  exact ⟨r, by simp [smul_eq_mul]⟩

/-- Elements of `DVRQuot π a` annihilated by `π^b` are divisible by `π^(a-b)`. -/
lemma exists_pow_smul_of_pow_smul_eq_zero (π : R) (hπ : Irreducible π)
    {a b : ℕ} (hba : b ≤ a) {x : DVRQuot π a}
    (hx : (π ^ b) • x = 0) :
    ∃ y : DVRQuot π a, x = (π ^ (a - b)) • y := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := (Ideal.span ({π ^ a} : Set R) : Submodule R R)) x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton, smul_eq_mul] at hx
  obtain ⟨t, ht⟩ := hx
  have hπb : π ^ b ≠ 0 := pow_ne_zero b hπ.ne_zero
  have hr : r = π ^ (a - b) * t := by
    apply mul_left_cancel₀ hπb
    have hsum : b + (a - b) = a := Nat.add_sub_of_le hba
    calc π ^ b * r = π ^ a * t := ht
      _ = π ^ (b + (a - b)) * t := by rw [hsum]
      _ = π ^ b * (π ^ (a - b) * t) := by rw [pow_add]; ring
  refine ⟨Submodule.Quotient.mk t, ?_⟩
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← hr]

lemma redQuot_eq_zero_of_mem_pi_smul (π : R) {a : ℕ} (ha : 1 ≤ a)
    {x : DVRQuot π a} (hx : ∃ y : DVRQuot π a, x = π • y) :
    redQuot π ha x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [map_smul, pi_smul_eq_zero_DVRQuot_one]

lemma redQuot_eq_zero_of_pow_smul_eq_zero (π : R) (hπ : Irreducible π)
    {a b : ℕ} (ha : 1 ≤ a) (hba : b ≤ a) (hlt : b < a) {x : DVRQuot π a}
    (hx : (π ^ b) • x = 0) : redQuot π ha x = 0 := by
  obtain ⟨y, rfl⟩ := exists_pow_smul_of_pow_smul_eq_zero π hπ hba hx
  apply redQuot_eq_zero_of_mem_pi_smul π ha
  have hd : 1 ≤ a - b := by omega
  obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hd
  refine ⟨(π ^ d) • y, ?_⟩
  rw [hd', pow_add, pow_one, smul_smul]

lemma redQuot_eq_zero_iff_mem_span (π : R) (hπ : Irreducible π)
    {a : ℕ} (ha : 1 ≤ a) (x : DVRQuot π a) :
    redQuot π ha x = 0 ↔ ∃ y : DVRQuot π a, x = π • y := by
  constructor
  · intro hx
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective
      (p := (Ideal.span ({π ^ a} : Set R) : Submodule R R)) x
    rw [redQuot_mk] at hx
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hx
    obtain ⟨t, ht⟩ := hx
    have hr : r = π * t := by
      simpa using ht
    refine ⟨Submodule.Quotient.mk t, ?_⟩
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← hr]
  · exact redQuot_eq_zero_of_mem_pi_smul π ha

end RedQuot

/-! ### Residue-field plumbing -/

section ResidueFieldPlumbing

variable [IsDomain R] [IsDiscreteValuationRing R]

lemma span_singleton_isMaximal (π : R) (hπ : Irreducible π) :
    (Ideal.span ({π} : Set R)).IsMaximal := by
  rw [← hπ.maximalIdeal_eq]
  infer_instance

/-- Ring equivalence `R ⧸ (π) ≃+* ResidueField R` for an irreducible `π`. -/
private noncomputable def dvrQuotOneRingEquivResidueField (π : R) (hπ : Irreducible π) :
    DVRQuot π 1 ≃+* IsLocalRing.ResidueField R := by
  have hEq : Ideal.span ({π ^ 1} : Set R) = IsLocalRing.maximalIdeal R := by
    rw [pow_one, ← hπ.maximalIdeal_eq]
  exact (Ideal.quotientEquivAlgOfEq R hEq).toRingEquiv

lemma card_DVRQuot_one_eq_card_residueField (π : R) (hπ : Irreducible π) :
    Nat.card (DVRQuot π 1) = Nat.card (IsLocalRing.ResidueField R) := by
  have hEq : Ideal.span ({π ^ 1} : Set R) = IsLocalRing.maximalIdeal R := by
    rw [pow_one, ← hπ.maximalIdeal_eq]
  unfold DVRQuot IsLocalRing.ResidueField
  rw [hEq]

/-- A `Field` structure on `DVRQuot π 1` when `π` is irreducible. -/
private noncomputable def dvrQuotOneField (π : R) (hπ : Irreducible π) : Field (DVRQuot π 1) := by
  haveI : (Ideal.span ({π ^ 1} : Set R)).IsMaximal := by
    rw [pow_one]
    exact span_singleton_isMaximal π hπ
  exact Ideal.Quotient.field (Ideal.span ({π ^ 1} : Set R))

lemma finite_residueField_of_finite_DVRQuot_one (π : R) (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] : Finite (IsLocalRing.ResidueField R) :=
  Finite.of_equiv (DVRQuot π 1) (dvrQuotOneRingEquivResidueField π hπ).toEquiv

lemma finite_DVRQuot_one_of_finite_residueField (π : R) (hπ : Irreducible π)
    [Finite (IsLocalRing.ResidueField R)] : Finite (DVRQuot π 1) :=
  Finite.of_equiv (IsLocalRing.ResidueField R) (dvrQuotOneRingEquivResidueField π hπ).toEquiv.symm

/-- Linear-space part of (7): cardinality of `GL_a` over a finite field. -/
theorem card_GL_field (k : Type*) [Field k] [Fintype k] (a : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin a) k) =
      ∏ i : Fin a, (Fintype.card k ^ a - Fintype.card k ^ (i : ℕ)) := by
  simp [Matrix.card_GL_field (𝔽 := k) a]

end ResidueFieldPlumbing

/-! ### Reduction modulo `π` on entries of an endomorphism -/

section AutReduction

open scoped Classical

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- General cardinal formula: for a surjective additive hom between finite types,
`|A| = |ker f| * |B|`. -/
lemma card_eq_card_ker_mul_of_surjective {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Finite M] [Finite N] (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Nat.card M = Nat.card (LinearMap.ker f) * Nat.card N := by
  classical
  choose s hs using hf
  let e : M ≃ LinearMap.ker f × N :=
    { toFun := fun m =>
        (⟨m - s (f m), by
          rw [LinearMap.mem_ker, map_sub, hs (f m), sub_self]⟩, f m)
      invFun := fun p => (p.1 : M) + s p.2
      left_inv := fun m => by
        change (m - s (f m)) + s (f m) = m
        abel
      right_inv := fun p => by
        ext
        · change ((p.1 : M) + s p.2 - s (f ((p.1 : M) + s p.2))) = (p.1 : M)
          rw [map_add, LinearMap.mem_ker.mp p.1.2, zero_add, hs p.2, add_sub_cancel_right]
        · change f ((p.1 : M) + s p.2) = p.2
          rw [map_add, LinearMap.mem_ker.mp p.1.2, zero_add, hs p.2] }
  rw [Nat.card_congr e, Nat.card_prod]

/-- Reduction of an entry `Hom(R/π^{e_j}, R/π^{e_i}) → R/π`, `f ↦ f(1) mod π`. -/
private noncomputable def entryRed (π : R) {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (i j : Fin n) :
    (DVRQuot π (e j) →ₗ[R] DVRQuot π (e i)) →ₗ[R] DVRQuot π 1 :=
  { toFun := fun f => redQuot π (he i) (f (Submodule.Quotient.mk (1 : R)))
    map_add' := by intro f g; simp
    map_smul' := by intro r f; simp }

@[simp] lemma entryRed_apply (π : R) {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (i j : Fin n) (f : DVRQuot π (e j) →ₗ[R] DVRQuot π (e i)) :
    entryRed π e he i j f =
      redQuot π (he i) (f (Submodule.Quotient.mk (1 : R))) := rfl

lemma homEquivKilled_symm_apply_one {M : Type*} [AddCommGroup M] [Module R M]
    (π : R) (a : ℕ) (m : killed (M := M) π a) :
    ((homEquivKilled (M := M) π a).symm m) (Submodule.Quotient.mk (1 : R)) = (m : M) := by
  change (Submodule.liftQ (Ideal.span ({π ^ a} : Set R))
    (LinearMap.toSpanSingleton R M (m : M)) _) (Submodule.Quotient.mk (1 : R)) = (m : M)
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
  simp

lemma entryRed_surjective_of_le (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) {i j : Fin n}
    (hle : e i ≤ e j) :
    Function.Surjective (entryRed π e he i j) := by
  classical
  intro c
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := (Ideal.span ({π ^ 1} : Set R) : Submodule R R)) c
  let m : killed (M := DVRQuot π (e i)) π (e j) :=
    ⟨Submodule.Quotient.mk r, by
      rw [killed, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
      exact pow_smul_DVRQuot_eq_zero_of_le π hle (Submodule.Quotient.mk r)⟩
  let f : DVRQuot π (e j) →ₗ[R] DVRQuot π (e i) :=
    (homEquivKilled (M := DVRQuot π (e i)) π (e j)).symm m
  refine ⟨f, ?_⟩
  rw [entryRed_apply, homEquivKilled_symm_apply_one]
  exact redQuot_mk π (he i) r

lemma entryRed_eq_zero_of_gt (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) {i j : Fin n}
    (hgt : e j < e i) (f : DVRQuot π (e j) →ₗ[R] DVRQuot π (e i)) :
    entryRed π e he i j f = 0 := by
  rw [entryRed_apply]
  apply redQuot_eq_zero_of_pow_smul_eq_zero π hπ (ha := he i)
    (b := e j) (Nat.le_of_lt hgt) hgt
  have h1 : (π ^ e j) • f (Submodule.Quotient.mk (1 : R)) =
      f ((π ^ e j) • (Submodule.Quotient.mk (1 : R) : DVRQuot π (e j))) := by
    rw [map_smul]
  rw [h1, pow_smul_DVRQuot_eq_zero π (e j) (Submodule.Quotient.mk 1), map_zero]

lemma card_entryRed_ker (π : R) (hπ : Irreducible π) [Finite (DVRQuot π 1)]
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) (i j : Fin n) :
    Nat.card (LinearMap.ker (entryRed π e he i j)) =
      (Nat.card (DVRQuot π 1)) ^
        (min (e i) (e j) - if e i ≤ e j then 1 else 0) := by
  classical
  let q := Nat.card (DVRQuot π 1)
  haveI : Nonempty (DVRQuot π 1) := ⟨0⟩
  have hqpos : 0 < q := Nat.card_pos
  by_cases hle : e i ≤ e j
  · haveI hfinAll : ∀ a : ℕ, Finite (DVRQuot π a) := fun a => finite_DVRQuot π hπ a
    haveI : Finite (DVRQuot π (e j) →ₗ[R] DVRQuot π (e i)) := by
      haveI hk : Finite (killed (M := DVRQuot π (e i)) π (e j)) := inferInstance
      exact Finite.of_equiv (killed (M := DVRQuot π (e i)) π (e j))
        (homEquivKilled (M := DVRQuot π (e i)) π (e j)).symm
    have hsurj : Function.Surjective (entryRed π e he i j) :=
      entryRed_surjective_of_le π hπ e he hle
    have hcard := card_eq_card_ker_mul_of_surjective (entryRed π e he i j) hsurj
    have hhom : Nat.card (DVRQuot π (e j) →ₗ[R] DVRQuot π (e i)) = q ^ min (e i) (e j) := by
      rw [card_hom_DVRQuot π hπ (e j) (e i), min_comm]
    have hmin : min (e i) (e j) = e i := min_eq_left hle
    have hpow : q ^ (e i - 1) * q = q ^ e i := by
      rw [← pow_succ, Nat.sub_add_cancel (he i)]
    have hcond : (if e i ≤ e j then (1 : ℕ) else 0) = 1 := if_pos hle
    rw [hcond, hmin]
    rw [hhom, hmin] at hcard
    change Nat.card (LinearMap.ker (entryRed π e he i j)) = q ^ (e i - 1)
    have hcard' : q ^ (e i - 1) * q = Nat.card (LinearMap.ker (entryRed π e he i j)) * q := by
      rw [hpow]
      exact hcard
    exact (Nat.eq_of_mul_eq_mul_right hqpos hcard').symm
  · have hgt : e i > e j := Nat.lt_of_not_ge hle
    have hzero : entryRed π e he i j = 0 := by
      ext f
      exact entryRed_eq_zero_of_gt π hπ e he hgt f
    have hker : LinearMap.ker (entryRed π e he i j) = ⊤ := by
      rw [hzero]
      simp
    rw [hker]
    rw [Nat.card_congr (Submodule.topEquiv (R := R)
      (M := DVRQuot π (e j) →ₗ[R] DVRQuot π (e i))).toEquiv]
    calc Nat.card (DVRQuot π (e j) →ₗ[R] DVRQuot π (e i))
        = q ^ min (e i) (e j) := by
          rw [card_hom_DVRQuot π hπ (e j) (e i), min_comm]
      _ = q ^ (min (e i) (e j) - if e i ≤ e j then 1 else 0) := by
        have hcond : (if e i ≤ e j then (1 : ℕ) else 0) = 0 := if_neg hle
        rw [hcond, Nat.sub_zero]

end AutReduction

/-! ### The reduction map on endomorphisms and its kernel -/

section EndReduction

open scoped Classical

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- `E_μ = ∑ᵢ∑ⱼ min(eᵢ,eⱼ)`. -/
private noncomputable def minSum {n : ℕ} (e : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, min (e i) (e j)

/-- Number `D_μ` of allowed entries (`eᵢ ≤ eⱼ`) in the parabolic reduction. -/
private noncomputable def allowedPairCount {n : ℕ} (e : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if e i ≤ e j then (1 : ℕ) else 0

/-- Reduction modulo `π` of an endomorphism of `CyclicProd π e`, as a matrix over `k`. -/
private noncomputable def redMat (π : R) {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (A : Module.End R (CyclicProd π e)) :
    Matrix (Fin n) (Fin n) (DVRQuot π 1) :=
  fun i j => entryRed π e he i j ((endEntryEquiv π e A) i j)

lemma redMat_apply (π : R) {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (A : Module.End R (CyclicProd π e)) (i j : Fin n) :
    redMat π e he A i j =
      entryRed π e he i j ((endEntryEquiv π e A) i j) := rfl

lemma redMat_eq_zero_of_gt (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (A : Module.End R (CyclicProd π e)) {i j : Fin n} (hgt : e j < e i) :
    redMat π e he A i j = 0 :=
  entryRed_eq_zero_of_gt π hπ e he hgt _

/-- Kernel of reduction is the product of the entry-level kernels. -/
private noncomputable def redMatKerEquiv (π : R) {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    {A : Module.End R (CyclicProd π e) // redMat π e he A = 0} ≃
      ((i : Fin n) → (j : Fin n) →
        LinearMap.ker (entryRed π e he i j)) :=
  { toFun := fun A i j =>
      ⟨(endEntryEquiv π e A.1) i j, by
        have h := congrFun (congrFun A.2 i) j
        exact h⟩
    invFun := fun f =>
      ⟨(endEntryEquiv π e).symm (fun i j => (f i j : DVRQuot π (e j) →ₗ[R] DVRQuot π (e i))),
        by
          ext i j
          simp only [redMat, Matrix.zero_apply, LinearMap.zero_apply]
          change entryRed π e he i j
            ((endEntryEquiv π e ((endEntryEquiv π e).symm
              (fun i j => (f i j : DVRQuot π (e j) →ₗ[R] DVRQuot π (e i))))) i j) = 0
          rw [(endEntryEquiv π e).apply_symm_apply]
          exact (f i j).2⟩
    left_inv := fun A => by
      apply Subtype.ext
      simpa using (endEntryEquiv π e).symm_apply_apply A.1
    right_inv := fun f => by
      funext i
      funext j
      apply Subtype.ext
      change ((endEntryEquiv π e) ((endEntryEquiv π e).symm
        (fun i j => (f i j : DVRQuot π (e j) →ₗ[R] DVRQuot π (e i)))) i j) =
          (f i j : DVRQuot π (e j) →ₗ[R] DVRQuot π (e i))
      rw [(endEntryEquiv π e).apply_symm_apply] }

lemma card_redMat_ker (π : R) (hπ : Irreducible π) [Finite (DVRQuot π 1)]
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    Nat.card {A : Module.End R (CyclicProd π e) // redMat π e he A = 0} =
      (Nat.card (DVRQuot π 1)) ^ (minSum e - allowedPairCount e) := by
  classical
  let q := Nat.card (DVRQuot π 1)
  haveI hfinQ : ∀ a : ℕ, Finite (DVRQuot π a) := fun a => finite_DVRQuot π hπ a
  haveI hfinCY : Finite (CyclicProd π e) := finite_cyclicProd π hπ e
  rw [Nat.card_congr (redMatKerEquiv π e he)]
  rw [Nat.card_pi]
  have hinner : ∀ i : Fin n,
      Nat.card ((j : Fin n) → LinearMap.ker (entryRed π e he i j)) =
        ∏ j : Fin n, q ^ (min (e i) (e j) - if e i ≤ e j then 1 else 0) := by
    intro i
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact card_entryRed_ker π hπ e he i j
  calc (∏ i : Fin n, Nat.card ((j : Fin n) → LinearMap.ker (entryRed π e he i j)))
      = ∏ i : Fin n, ∏ j : Fin n,
          q ^ (min (e i) (e j) - if e i ≤ e j then 1 else 0) := by
        refine Finset.prod_congr rfl fun i _ => hinner i
    _ = ∏ i : Fin n, q ^ (∑ j : Fin n,
          (min (e i) (e j) - if e i ≤ e j then 1 else 0)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]
    _ = q ^ (∑ i : Fin n, ∑ j : Fin n,
          (min (e i) (e j) - if e i ≤ e j then 1 else 0)) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = q ^ (minSum e - allowedPairCount e) := by
        congr 1
        have hpoint : ∀ i j : Fin n,
            min (e i) (e j) =
              (min (e i) (e j) - if e i ≤ e j then 1 else 0) +
                (if e i ≤ e j then 1 else 0) := by
          intro i j
          by_cases h : e i ≤ e j
          · have hmin : min (e i) (e j) = e i := min_eq_left h
            rw [hmin, if_pos h]
            exact (Nat.sub_add_cancel (he i)).symm
          · rw [if_neg h]
            simp
        have hsum : minSum e =
            (∑ i : Fin n, ∑ j : Fin n,
              (min (e i) (e j) - if e i ≤ e j then 1 else 0)) +
            (∑ i : Fin n, ∑ j : Fin n, if e i ≤ e j then 1 else 0) := by
          unfold minSum
          calc (∑ i : Fin n, ∑ j : Fin n, min (e i) (e j))
              = ∑ i : Fin n, ∑ j : Fin n,
                  ((min (e i) (e j) - if e i ≤ e j then 1 else 0) +
                    (if e i ≤ e j then 1 else 0)) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                exact hpoint i j
            _ = (∑ i : Fin n, ∑ j : Fin n,
                  (min (e i) (e j) - if e i ≤ e j then 1 else 0)) +
                (∑ i : Fin n, ∑ j : Fin n, if e i ≤ e j then 1 else 0) := by
                simp only [Finset.sum_add_distrib]
        unfold allowedPairCount
        omega

end EndReduction

section EndReductionLinear

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- Linear version of `endEntryEquiv`. -/
private noncomputable def endEntryLinearEquiv (π : R) {n : ℕ} (m : Fin n → ℕ) :
    Module.End R (CyclicProd π m) ≃ₗ[R]
      ((i : Fin n) → (j : Fin n) → (DVRQuot π (m j) →ₗ[R] DVRQuot π (m i))) :=
  (LinearEquiv.linearMapPi (R := R) (S := R) (M₂ := CyclicProd π m)
      (φ := fun i => DVRQuot π (m i))).symm.trans
    (LinearEquiv.piCongrRight fun i =>
      (LinearMap.lsum R (fun j : Fin n => DVRQuot π (m j)) R).symm)

lemma endEntryEquiv_eq_linearEquiv (π : R) {n : ℕ} (m : Fin n → ℕ) :
    (endEntryEquiv π m : Module.End R (CyclicProd π m) → _) =
      endEntryLinearEquiv π m := rfl

lemma endEntryEquiv_apply_single (π : R) {n : ℕ} (e : Fin n → ℕ)
    (A : Module.End R (CyclicProd π e)) (i j : Fin n) (x : DVRQuot π (e j)) :
    ((endEntryEquiv π e A) i j) x = (A (Pi.single j x)) i := by
  unfold endEntryEquiv
  rfl

/-- The reduction map on endomorphisms as an `R`-linear map to matrices over `k`. -/
private noncomputable def redMatLinear (π : R) {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    Module.End R (CyclicProd π e) →ₗ[R] Matrix (Fin n) (Fin n) (DVRQuot π 1) :=
  { toFun := fun A => redMat π e he A
    map_add' := by
      intro A B
      ext i j
      let f := endEntryLinearEquiv π e
      let g := entryRed π e he i j
      have h := congrFun (congrFun (f.map_add A B) i) j
      change g ((endEntryEquiv π e (A + B)) i j) =
        g ((endEntryEquiv π e A) i j) + g ((endEntryEquiv π e B) i j)
      have h' : (endEntryEquiv π e (A + B)) i j =
          (endEntryEquiv π e A) i j + (endEntryEquiv π e B) i j := h
      rw [h']
      exact g.map_add _ _
    map_smul' := by
      intro r A
      ext i j
      let f := endEntryLinearEquiv π e
      let g := entryRed π e he i j
      have h := congrFun (congrFun (f.map_smul r A) i) j
      change g ((endEntryEquiv π e (r • A)) i j) =
        r • g ((endEntryEquiv π e A) i j)
      have h' : (endEntryEquiv π e (r • A)) i j =
          r • (endEntryEquiv π e A) i j := h
      rw [h']
      exact g.map_smul r _ }

@[simp] lemma redMatLinear_apply (π : R) {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (A : Module.End R (CyclicProd π e)) :
    redMatLinear π e he A = redMat π e he A := rfl

lemma card_redMat_fiber (π : R) (hπ : Irreducible π) [Finite (DVRQuot π 1)]
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    {M : Matrix (Fin n) (Fin n) (DVRQuot π 1)}
    (hM : ∃ A : Module.End R (CyclicProd π e), redMat π e he A = M) :
    Nat.card {A : Module.End R (CyclicProd π e) // redMat π e he A = M} =
      (Nat.card (DVRQuot π 1)) ^ (minSum e - allowedPairCount e) := by
  classical
  obtain ⟨A0, rfl⟩ := hM
  let f := redMatLinear π e he
  let e1 : {A : Module.End R (CyclicProd π e) //
        redMat π e he A = redMat π e he A0} ≃
      {B : Module.End R (CyclicProd π e) // redMat π e he B = 0} :=
    { toFun := fun A => ⟨A.1 - A0, by
        change f (A.1 - A0) = 0
        rw [f.map_sub]
        have hA : f A.1 = f A0 := A.2
        rw [hA, sub_self]⟩
      invFun := fun B => ⟨A0 + B.1, by
        change f (A0 + B.1) = f A0
        rw [f.map_add]
        have hB : f B.1 = 0 := B.2
        rw [hB, add_zero]⟩
      left_inv := fun A => by
        apply Subtype.ext
        dsimp only
        change A0 + (A.1 - A0) = A.1
        abel
      right_inv := fun B => by
        apply Subtype.ext
        dsimp only
        change (A0 + B.1) - A0 = B.1
        abel }
  rw [Nat.card_congr e1]
  exact card_redMat_ker π hπ e he

lemma redMat_blockTriangular (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (A : Module.End R (CyclicProd π e)) :
    (redMat π e he A).BlockTriangular e := by
  intro i j hlt
  exact redMat_eq_zero_of_gt π hπ e he A hlt

lemma exists_redMat_eq (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (M : Matrix (Fin n) (Fin n) (DVRQuot π 1)) (hM : M.BlockTriangular e) :
    ∃ A : Module.End R (CyclicProd π e), redMat π e he A = M := by
  classical
  have hchoose : ∀ i j : Fin n,
      ∃ f : DVRQuot π (e j) →ₗ[R] DVRQuot π (e i),
        entryRed π e he i j f = M i j := by
    intro i j
    by_cases hle : e i ≤ e j
    · exact entryRed_surjective_of_le π hπ e he hle (M i j)
    · have hlt : e j < e i := Nat.lt_of_not_ge hle
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact (hM hlt).symm
  choose f hf using hchoose
  refine ⟨(endEntryEquiv π e).symm f, ?_⟩
  ext i j
  change entryRed π e he i j
    ((endEntryEquiv π e ((endEntryEquiv π e).symm f)) i j) = M i j
  rw [(endEntryEquiv π e).apply_symm_apply]
  exact hf i j

/-- Allowed entries `(i,j)` with `e i ≤ e j` are in bijection with matrices. -/
private noncomputable def blockTriangularEquiv (k : Type*) [Zero k]
    {n : ℕ} (e : Fin n → ℕ) :
    {M : Matrix (Fin n) (Fin n) k // M.BlockTriangular e} ≃
      ({p : Fin n × Fin n // e p.1 ≤ e p.2} → k) :=
  { toFun := fun M p => M.1 p.1.1 p.1.2
    invFun := fun f =>
      ⟨fun i j => if h : e i ≤ e j then f ⟨(i, j), h⟩ else 0, by
        intro i j hlt
        have h : ¬ e i ≤ e j := Nat.not_le.mpr hlt
        simp [h]⟩
    left_inv := fun M => by
      ext i j
      by_cases h : e i ≤ e j
      · simp [h]
      · have hlt : e j < e i := Nat.lt_of_not_ge h
        simp only [dif_neg h]
        exact (M.2 hlt).symm
    right_inv := fun f => by
      ext p
      simp only [dif_pos p.2] }

lemma card_blockTriangular (k : Type*) [Zero k] [Finite k]
    {n : ℕ} (e : Fin n → ℕ) :
    Nat.card {M : Matrix (Fin n) (Fin n) k // M.BlockTriangular e} =
      (Nat.card k) ^ (allowedPairCount e) := by
  classical
  rw [Nat.card_congr (blockTriangularEquiv k e)]
  rw [Nat.card_pi]
  have hcard : Fintype.card {p : Fin n × Fin n // e p.1 ≤ e p.2} =
      allowedPairCount e := by
    rw [Fintype.card_subtype]
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    unfold allowedPairCount
    rfl
  calc (∏ _p : {p : Fin n × Fin n // e p.1 ≤ e p.2}, Nat.card k)
      = (Nat.card k) ^ Fintype.card {p : Fin n × Fin n // e p.1 ≤ e p.2} := by
        rw [Finset.prod_const, Finset.card_univ]
    _ = (Nat.card k) ^ allowedPairCount e := by rw [hcard]

end EndReductionLinear

section QuotientAction

open scoped Pointwise

variable [IsDomain R] [IsDiscreteValuationRing R]

lemma mk_mul_eq_smul_DVRQuot_one (π : R) (r : R) (c : DVRQuot π 1) :
    (Submodule.Quotient.mk r : DVRQuot π 1) * c = r • c := by
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := (Ideal.span ({π ^ 1} : Set R) : Submodule R R)) c
  rw [← Submodule.Quotient.mk_smul]
  rw [smul_eq_mul]
  change Ideal.Quotient.mk (Ideal.span ({π ^ 1} : Set R)) r *
      Ideal.Quotient.mk (Ideal.span ({π ^ 1} : Set R)) s =
    Ideal.Quotient.mk (Ideal.span ({π ^ 1} : Set R)) (r * s)
  rw [map_mul]

lemma redQuot_hom_apply (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) (i j : Fin n)
    (f : DVRQuot π (e j) →ₗ[R] DVRQuot π (e i)) (x : DVRQuot π (e j)) :
    redQuot π (he i) (f x) =
      redQuot π (he i) (f (Submodule.Quotient.mk (1 : R))) * redQuot π (he j) x := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := (Ideal.span ({π ^ (e j)} : Set R) : Submodule R R)) x
  have hsmul : Submodule.Quotient.mk (r : R) = r • (Submodule.Quotient.mk (1 : R) : DVRQuot π (e j)) := by
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    simp
  have h1 : f (Submodule.Quotient.mk (r : R)) =
      r • f (Submodule.Quotient.mk (1 : R)) := by
    rw [hsmul, map_smul]
  rw [h1, map_smul, redQuot_mk, mul_comm]
  exact (mk_mul_eq_smul_DVRQuot_one π r _).symm

private noncomputable def modMap (π : R) {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    CyclicProd π e →ₗ[R] (Fin n → DVRQuot π 1) :=
  LinearMap.pi fun i => (redQuot π (he i)).comp (LinearMap.proj i)

@[simp] lemma modMap_apply (π : R) {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (x : CyclicProd π e) (i : Fin n) :
    modMap π e he x i = redQuot π (he i) (x i) := rfl

lemma modMap_surjective (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    Function.Surjective (modMap π e he) := by
  intro v
  have hcoord : ∀ i : Fin n, ∃ y : DVRQuot π (e i),
      redQuot π (he i) y = v i := by
    intro i
    exact redQuot_surjective π (he i) (v i)
  choose y hy using hcoord
  exact ⟨y, by ext i; simp [hy i]⟩

lemma modMap_A (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (A : Module.End R (CyclicProd π e)) (x : CyclicProd π e) :
    modMap π e he (A x) =
      Matrix.toLin' (redMat π e he A) (modMap π e he x) := by
  classical
  ext i
  have hxsum : x = ∑ j : Fin n, Pi.single j (x j) := by
    rw [Finset.univ_sum_single]
  have hAi : (A x) i = ∑ j : Fin n,
      ((endEntryEquiv π e A) i j) (x j) := by
    conv_lhs => rw [hxsum]
    rw [map_sum]
    simp [endEntryEquiv_apply_single]
  rw [modMap_apply, hAi, map_sum]
  rw [show (∑ j : Fin n, redQuot π (he i) (((endEntryEquiv π e A) i j) (x j))) =
      ∑ j : Fin n, redMat π e he A i j * modMap π e he x j from ?_]
  · simp [Matrix.mulVec, dotProduct]
  · apply Finset.sum_congr rfl
    intro j _
    rw [redQuot_hom_apply π hπ e he i j ((endEntryEquiv π e A) i j) (x j)]
    rfl

lemma modMap_eq_zero_of_mem_pi_smul (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    {z : CyclicProd π e} (hz : z ∈ π • (⊤ : Submodule R (CyclicProd π e))) :
    modMap π e he z = 0 := by
  rw [Submodule.mem_smul_pointwise_iff_exists] at hz
  obtain ⟨y, -, rfl⟩ := hz
  ext i
  rw [modMap_apply, Pi.smul_apply, map_smul]
  exact pi_smul_eq_zero_DVRQuot_one π _

lemma mem_pi_smul_of_modMap_eq_zero (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    {z : CyclicProd π e} (hz : modMap π e he z = 0) :
    z ∈ π • (⊤ : Submodule R (CyclicProd π e)) := by
  classical
  rw [Submodule.mem_smul_pointwise_iff_exists]
  have hex : ∀ i : Fin n, ∃ y : DVRQuot π (e i), z i = π • y := by
    intro i
    have hzi : redQuot π (he i) (z i) = 0 := by
      have := congrFun hz i
      simpa [modMap_apply] using this
    exact (redQuot_eq_zero_iff_mem_span π hπ (he i) (z i)).mp hzi
  choose y hy using hex
  refine ⟨y, trivial, ?_⟩
  ext i
  exact (hy i).symm

lemma le_jacobson_bot_span_irreducible (π : R) (hπ : Irreducible π) :
    Ideal.span ({π} : Set R) ≤ (⊥ : Ideal R).jacobson := by
  rw [Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal, ← hπ.maximalIdeal_eq]

lemma surjective_of_redMat_bijective (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (A : Module.End R (CyclicProd π e))
    (hM : Function.Bijective (Matrix.toLin' (redMat π e he A))) :
    Function.Surjective A := by
  classical
  haveI : Module.Finite R (CyclicProd π e) := inferInstance
  have hle : (⊤ : Submodule R (CyclicProd π e)) ≤
      LinearMap.range A ⊔ Ideal.span ({π} : Set R) • (⊤ : Submodule R (CyclicProd π e)) := by
    intro y _
    obtain ⟨u, hu⟩ := hM.2 (modMap π e he y)
    obtain ⟨x, hx⟩ := modMap_surjective π hπ e he u
    have hmv : modMap π e he (A x) = modMap π e he y := by
      rw [modMap_A π hπ e he A x, hx, hu]
    have hz : y - A x ∈ π • (⊤ : Submodule R (CyclicProd π e)) := by
      apply mem_pi_smul_of_modMap_eq_zero π hπ e he
      rw [map_sub, hmv, sub_self]
    have hz' : y - A x ∈
        Ideal.span ({π} : Set R) • (⊤ : Submodule R (CyclicProd π e)) := by
      rwa [Submodule.ideal_span_singleton_smul]
    have hxrange : A x ∈ LinearMap.range A := ⟨x, rfl⟩
    have hysum : y = A x + (y - A x) := by abel
    rw [hysum]
    exact Submodule.add_mem_sup hxrange hz' 
  have hrange : (⊤ : Submodule R (CyclicProd π e)) ≤ LinearMap.range A := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := Ideal.span ({π} : Set R)) (N := LinearMap.range A)
      Module.Finite.fg_top
    · exact le_jacobson_bot_span_irreducible π hπ
    · exact hle
  intro y
  exact hrange trivial

lemma redMat_bijective_of_bijective (π : R) (hπ : Irreducible π)
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (A : Module.End R (CyclicProd π e)) (hA : Function.Bijective A) :
    Function.Bijective (Matrix.toLin' (redMat π e he A)) := by
  classical
  let M := Matrix.toLin' (redMat π e he A)
  have hcomp : ∀ x, M (modMap π e he x) = modMap π e he (A x) := by
    intro x
    rw [modMap_A π hπ e he A x]
  constructor
  · intro u v huv
    obtain ⟨x, rfl⟩ := modMap_surjective π hπ e he u
    obtain ⟨y, rfl⟩ := modMap_surjective π hπ e he v
    have h : modMap π e he (A x) = modMap π e he (A y) := by
      rw [← hcomp x, ← hcomp y, huv]
    have hz : A x - A y ∈ π • (⊤ : Submodule R (CyclicProd π e)) := by
      apply mem_pi_smul_of_modMap_eq_zero π hπ e he
      rw [map_sub, h, sub_self]
    have hz' := (Submodule.mem_smul_pointwise_iff_exists (A x - A y) π
      (⊤ : Submodule R (CyclicProd π e))).mp hz
    obtain ⟨z, -, hzA⟩ := hz' 
    have hAxy : A (x - y) = π • z := by
      rw [map_sub]; exact hzA.symm
    -- use linear inverse of A
    let Ainv : CyclicProd π e →ₗ[R] CyclicProd π e :=
      (LinearEquiv.ofBijective A hA).symm.toLinearMap
    have hxsub : x - y = π • Ainv z := by
      have : x - y = Ainv (A (x - y)) := by
        exact ((LinearEquiv.ofBijective A hA).symm_apply_apply (x - y)).symm
      rw [this, hAxy, map_smul]
    have hxy : x - y ∈ π • (⊤ : Submodule R (CyclicProd π e)) := by
      rw [Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨Ainv z, Submodule.mem_top, hxsub.symm⟩
    have hzero : modMap π e he (x - y) = 0 :=
      modMap_eq_zero_of_mem_pi_smul π hπ e he hxy
    rw [map_sub, sub_eq_zero] at hzero
    rw [hzero]
  · intro v
    obtain ⟨x, rfl⟩ := modMap_surjective π hπ e he v
    obtain ⟨y, hy⟩ := hA.2 x
    refine ⟨modMap π e he y, ?_⟩
    rw [hcomp, hy]

end QuotientAction

section AutCard

open scoped Classical

variable [IsDomain R] [IsDiscreteValuationRing R]

lemma matrix_toLin'_bijective_iff_det_ne_zero {k : Type*} [Field k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) k) :
    Function.Bijective (Matrix.toLin' M) ↔ M.det ≠ 0 := by
  constructor
  · intro hbij
    let E : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
      LinearEquiv.ofBijective (Matrix.toLin' M) hbij
    let N : Matrix (Fin n) (Fin n) k :=
      LinearMap.toMatrix' (E.symm : (Fin n → k) →ₗ[k] (Fin n → k))
    have hcomp : Matrix.toLin' (M * N) = LinearMap.id := by
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      apply LinearMap.ext
      intro v
      change Matrix.toLin' M (E.symm v) = v
      exact E.apply_symm_apply v
    have hMN : M * N = 1 := by
      apply Matrix.toLin'.injective
      rw [hcomp, Matrix.toLin'_one]
    exact Matrix.det_ne_zero_of_right_inverse hMN
  · intro hdet
    have hunit : IsUnit M := by
      rw [Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr hdet
    obtain ⟨u, rfl⟩ := hunit
    let inv : (Fin n → k) →ₗ[k] (Fin n → k) :=
      Matrix.toLin' (↑u⁻¹ : Matrix (Fin n) (Fin n) k)
    have hleft : Function.LeftInverse inv (Matrix.toLin' (↑u : Matrix (Fin n) (Fin n) k)) := by
      intro v
      change Matrix.toLin' (↑u⁻¹ : Matrix (Fin n) (Fin n) k)
        (Matrix.toLin' (↑u : Matrix (Fin n) (Fin n) k) v) = v
      rw [← Matrix.toLin'_mul_apply]
      simp
    have hright : Function.RightInverse inv (Matrix.toLin' (↑u : Matrix (Fin n) (Fin n) k)) := by
      intro v
      change Matrix.toLin' (↑u : Matrix (Fin n) (Fin n) k)
        (Matrix.toLin' (↑u⁻¹ : Matrix (Fin n) (Fin n) k) v) = v
      rw [← Matrix.toLin'_mul_apply]
      simp
    exact ⟨hleft.injective, hright.surjective⟩

/-- Linear automorphisms as bijective linear endomorphisms. -/
private noncomputable def linearAutEquivBijectiveEnd (π : R) {n : ℕ} (e : Fin n → ℕ) :
    (CyclicProd π e ≃ₗ[R] CyclicProd π e) ≃
      {A : Module.End R (CyclicProd π e) // Function.Bijective A} where
  toFun E := ⟨E.toLinearMap, E.bijective⟩
  invFun A := LinearEquiv.ofBijective A.1 A.2
  left_inv E := by
    ext x
    rfl
  right_inv A := by
    apply Subtype.ext
    rfl

lemma bijective_iff_redMat_bijective (π : R) (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i)
    (A : Module.End R (CyclicProd π e)) :
    Function.Bijective A ↔
      Function.Bijective (Matrix.toLin' (redMat π e he A)) := by
  haveI hfin : Finite (CyclicProd π e) := finite_cyclicProd π hπ e
  constructor
  · exact redMat_bijective_of_bijective π hπ e he A
  · intro hM
    exact (surjective_of_redMat_bijective π hπ e he A hM).bijective_of_finite

/-- A general constant-fiber count: `|α| = |β| * K` for a surjection with all fibers of size `K`. -/
lemma nat_card_eq_mul_of_constant_fiber {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (K : ℕ)
    (hfib : ∀ b : β, Nat.card {a : α // f a = b} = K) :
    Nat.card α = Nat.card β * K := by
  classical
  haveI := Fintype.ofFinite α
  haveI := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 : Fintype.card α = Fintype.card (Σ b : β, {a : α // f a = b}) :=
    Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [h1, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, hfib]
  rw [Finset.sum_const, Finset.card_univ]
  simp [mul_comm]

/-- The largest level occurring in `e`. -/
private noncomputable def levelMax {n : ℕ} (e : Fin n → ℕ) : ℕ :=
  Finset.univ.sup e

lemma le_levelMax {n : ℕ} (e : Fin n → ℕ) (i : Fin n) : e i ≤ levelMax e :=
  Finset.le_sup (Finset.mem_univ i)

/-- The level of an index, as an element of `Fin (levelMax e + 1)`. -/
private noncomputable def levelOf {n : ℕ} (e : Fin n → ℕ) (i : Fin n) :
    Fin (levelMax e + 1) :=
  ⟨e i, Nat.lt_succ_of_le (le_levelMax e i)⟩

@[simp] lemma levelOf_val {n : ℕ} (e : Fin n → ℕ) (i : Fin n) :
    (levelOf e i).val = e i := rfl

/-- The indices at a fixed level `s`. -/
private abbrev blockIdx {n : ℕ} (e : Fin n → ℕ) (s : Fin (levelMax e + 1)) : Type :=
  {i : Fin n // e i = s.val}

lemma blockTriangular_level_iff {k : Type*} [Zero k] {n : ℕ} (e : Fin n → ℕ)
    (M : Matrix (Fin n) (Fin n) k) :
    M.BlockTriangular e ↔ M.BlockTriangular (levelOf e) := by
  constructor
  · intro h i j hij
    apply h
    exact Fin.lt_def.mp hij
  · intro h i j hij
    apply h
    exact Fin.lt_def.mpr hij

lemma det_eq_prod_blocks {k : Type*} [CommRing k] {n : ℕ} (e : Fin n → ℕ)
    (M : Matrix (Fin n) (Fin n) k) (hM : M.BlockTriangular e) :
    M.det = ∏ s : Fin (levelMax e + 1), (M.toSquareBlock e s.val).det := by
  classical
  have hM' : M.BlockTriangular (levelOf e) := (blockTriangular_level_iff e M).mp hM
  rw [Matrix.BlockTriangular.det_fintype hM']
  refine Finset.prod_congr rfl ?_
  intro s _
  have hdet := Matrix.equiv_block_det M
    (p := fun i => levelOf e i = s) (q := fun i => e i = s.val)
    (fun i => by
      constructor
      · intro h
        exact Fin.ext h
      · intro h
        exact congrArg Fin.val h)
  simpa [Matrix.toSquareBlock] using hdet


/-- An invertible block-triangular matrix is determined by its off-diagonal entries and its
invertible diagonal blocks. -/
private noncomputable def parabolicEquiv (k : Type*) [Field k] {n : ℕ} (e : Fin n → ℕ) :
    {M : Matrix (Fin n) (Fin n) k // M.BlockTriangular e ∧ M.det ≠ 0} ≃
      (({p : Fin n × Fin n // e p.1 < e p.2} → k) ×
        (∀ s : Fin (levelMax e + 1),
          Matrix.GeneralLinearGroup (blockIdx e s) k)) := by
  classical
  let toFun : {M : Matrix (Fin n) (Fin n) k // M.BlockTriangular e ∧ M.det ≠ 0} →
      (({p : Fin n × Fin n // e p.1 < e p.2} → k) ×
        (∀ s : Fin (levelMax e + 1),
          Matrix.GeneralLinearGroup (blockIdx e s) k)) := fun M =>
    ( fun p => M.1 p.1.1 p.1.2,
      fun s =>
        Matrix.GeneralLinearGroup.mkOfDetNeZero
          (M.1.toSquareBlock e s.val)
          (by
            have hne : (∏ t : Fin (levelMax e + 1),
                (M.1.toSquareBlock e t.val).det) ≠ 0 := by
              have hdetM : M.1.det ≠ 0 := M.2.2
              rwa [det_eq_prod_blocks e M.1 M.2.1] at hdetM
            exact (Finset.prod_ne_zero_iff.mp hne) s (Finset.mem_univ s)) )
  let invFun : (({p : Fin n × Fin n // e p.1 < e p.2} → k) ×
        (∀ s : Fin (levelMax e + 1),
          Matrix.GeneralLinearGroup (blockIdx e s) k)) →
      {M : Matrix (Fin n) (Fin n) k // M.BlockTriangular e ∧ M.det ≠ 0} := fun p =>
    let M : Matrix (Fin n) (Fin n) k := fun i j =>
      if hlt : e i < e j then p.1 ⟨(i, j), hlt⟩
      else if heq : e i = e j then
        (p.2 (levelOf e i) : Matrix (blockIdx e (levelOf e i)) (blockIdx e (levelOf e i)) k)
          ⟨i, (levelOf_val e i).symm⟩
          ⟨j, by change e j = e i; exact heq.symm⟩
      else 0
    have hbt : M.BlockTriangular e := by
      intro i j hlt
      have hlt' : ¬ e i < e j := Nat.not_lt.mpr (le_of_lt hlt)
      have hne : ¬ e i = e j := Nat.ne_of_gt hlt
      dsimp only [M]
      rw [dif_neg hlt', dif_neg hne]
    have hblock : ∀ s : Fin (levelMax e + 1),
        M.toSquareBlock e s.val =
          (p.2 s : Matrix (blockIdx e s) (blockIdx e s) k) := by
      intro s
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have hnotlt : ¬ e i < e j := by rw [hi, hj]; exact lt_irrefl _
      have heq : e i = e j := by rw [hi, hj]
      have hlevel : levelOf e i = s := by
        apply Fin.ext
        exact hi
      change M i j = (p.2 s : Matrix (blockIdx e s) (blockIdx e s) k) ⟨i, hi⟩ ⟨j, hj⟩
      dsimp only [M]
      rw [dif_neg hnotlt, dif_pos heq]
      cases hlevel
      congr 1 <;> exact Subtype.ext rfl
    have hdet : M.det ≠ 0 := by
      rw [det_eq_prod_blocks e M hbt]
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro s _
      rw [hblock s]
      exact Matrix.GeneralLinearGroup.det_ne_zero (p.2 s)
    ⟨M, hbt, hdet⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := ?_
      right_inv := ?_ }
  · intro M
    apply Subtype.ext
    change (invFun (toFun M)).1 = M.1
    ext i j
    change (invFun (toFun M)).1 i j = M.1 i j
    dsimp only [invFun, toFun]
    by_cases hlt : e i < e j
    · rw [dif_pos hlt]
    · rw [dif_neg hlt]
      by_cases heq : e i = e j
      · rw [dif_pos heq]
        change (M.1.toSquareBlock e (levelOf e i).val)
          ⟨i, (levelOf_val e i).symm⟩
          ⟨j, by change e j = e i; exact heq.symm⟩ = M.1 i j
        rfl
      · rw [dif_neg heq]
        have hgt : e j < e i := lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm heq)
        exact (M.2.1 hgt).symm
  · intro p
    change toFun (invFun p) = p
    apply Prod.ext
    · ext q
      change (toFun (invFun p)).1 q = p.1 q
      dsimp only [toFun, invFun]
      rw [dif_pos q.2]
    · funext s
      change (toFun (invFun p)).2 s = p.2 s
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      rcases i with ⟨a, ha⟩
      rcases j with ⟨b, hb⟩
      change (toFun (invFun p)).2 s ⟨a, ha⟩ ⟨b, hb⟩ = p.2 s ⟨a, ha⟩ ⟨b, hb⟩
      dsimp only [toFun, invFun]
      change (if hlt : e a < e b then p.1 ⟨(a, b), hlt⟩
        else if heq' : e a = e b then
          (p.2 (levelOf e a) :
            Matrix (blockIdx e (levelOf e a)) (blockIdx e (levelOf e a)) k)
            ⟨a, (levelOf_val e a).symm⟩
            ⟨b, by change e b = e a; exact heq'.symm⟩
        else 0) = (p.2 s : Matrix (blockIdx e s) (blockIdx e s) k) ⟨a, ha⟩ ⟨b, hb⟩
      have hnotlt : ¬ e a < e b := by
        rw [ha, hb]
        exact lt_irrefl _
      have heq : e a = e b := by
        rw [ha, hb]
      have hlevel : levelOf e a = s := by
        apply Fin.ext
        exact ha
      rw [dif_neg hnotlt, dif_pos heq]
      cases hlevel
      rfl


/-- Number of strictly upper (off-diagonal) allowed pairs. -/
private def offdiagCount {n : ℕ} (e : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if e i < e j then 1 else 0

/-- Multiplicity of level `s`. -/
private noncomputable def levelMult {n : ℕ} (e : Fin n → ℕ) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => e i = s)).card

lemma card_GL_reindex (k : Type*) [CommRing k] {m m' : Type*} [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] (eqv : m ≃ m') :
    Nat.card (Matrix.GeneralLinearGroup m k) =
      Nat.card (Matrix.GeneralLinearGroup m' k) := by
  classical
  let ringEquiv : Matrix m m k ≃+* Matrix m' m' k :=
    Matrix.reindexRingEquiv k eqv
  let unitEquiv : (Matrix m m k)ˣ ≃ (Matrix m' m' k)ˣ :=
    (Units.mapEquiv ringEquiv.toMulEquiv).toEquiv
  exact Nat.card_congr unitEquiv

lemma card_GL_blockIdx (k : Type*) [Field k] [Fintype k] {n : ℕ} (e : Fin n → ℕ)
    (s : Fin (levelMax e + 1)) :
    Nat.card (Matrix.GeneralLinearGroup (blockIdx e s) k) =
      ∏ i : Fin (levelMult e s.val),
        (Fintype.card k ^ levelMult e s.val - Fintype.card k ^ (i : ℕ)) := by
  classical
  have hcard : Fintype.card (blockIdx e s) = levelMult e s.val := by
    rw [Fintype.card_subtype]
    rfl
  let eqv : blockIdx e s ≃ Fin (levelMult e s.val) := Fintype.equivFinOfCardEq hcard
  calc Nat.card (Matrix.GeneralLinearGroup (blockIdx e s) k)
      = Nat.card (Matrix.GeneralLinearGroup (Fin (levelMult e s.val)) k) :=
        card_GL_reindex k eqv
    _ = ∏ i : Fin (levelMult e s.val),
        (Fintype.card k ^ levelMult e s.val - Fintype.card k ^ (i : ℕ)) :=
        card_GL_field k (levelMult e s.val)

lemma card_parabolic_inv (k : Type*) [Field k] [Fintype k] {n : ℕ} (e : Fin n → ℕ) :
    Nat.card {M : Matrix (Fin n) (Fin n) k // M.BlockTriangular e ∧ M.det ≠ 0} =
      (Fintype.card k) ^ (offdiagCount e) *
        ∏ s : Fin (levelMax e + 1),
          ∏ i : Fin (levelMult e s.val),
            (Fintype.card k ^ levelMult e s.val - Fintype.card k ^ (i : ℕ)) := by
  classical
  have hFinGl : ∀ s : Fin (levelMax e + 1),
      Finite (Matrix.GeneralLinearGroup (blockIdx e s) k) := fun s => by
    infer_instance
  have hFinOff : Finite ({p : Fin n × Fin n // e p.1 < e p.2} → k) := by
    infer_instance
  rw [Nat.card_congr (parabolicEquiv k e)]
  rw [Nat.card_prod]
  congr 1
  · rw [Nat.card_pi]
    have hcard : Fintype.card {p : Fin n × Fin n // e p.1 < e p.2} =
        offdiagCount e := by
      rw [Fintype.card_subtype]
      simp_rw [Finset.card_filter]
      rw [Fintype.sum_prod_type]
      unfold offdiagCount
      rfl
    calc (∏ _p : {p : Fin n × Fin n // e p.1 < e p.2}, Nat.card k)
        = (Nat.card k) ^ Fintype.card {p : Fin n × Fin n // e p.1 < e p.2} := by
          rw [Finset.prod_const, Finset.card_univ]
      _ = (Fintype.card k) ^ offdiagCount e := by
          rw [hcard, Nat.card_eq_fintype_card]
  · rw [Nat.card_pi]
    refine Finset.prod_congr rfl ?_
    intro s _
    exact card_GL_blockIdx k e s


/-- Reduction modulo `π` gives the exact factorisation of the automorphism count into the
kernel of entrywise reduction and the invertible block-triangular parabolic image. -/
theorem card_aut_cyclicProd_mid (π : R) (hπ : Irreducible π) [Finite (DVRQuot π 1)]
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    Nat.card (CyclicProd π e ≃ₗ[R] CyclicProd π e) =
      Nat.card {M : Matrix (Fin n) (Fin n) (DVRQuot π 1) //
          M.BlockTriangular e ∧ M.det ≠ 0} *
        (Nat.card (DVRQuot π 1)) ^ (minSum e - allowedPairCount e) := by
  classical
  have hmax : (Ideal.span ({π ^ 1} : Set R)).IsMaximal := by
    rw [pow_one]
    exact span_singleton_isMaximal π hπ
  letI hfield : Field (DVRQuot π 1) := Ideal.Quotient.field _
  let P := {M : Matrix (Fin n) (Fin n) (DVRQuot π 1) //
    M.BlockTriangular e ∧ M.det ≠ 0}
  haveI : Finite (CyclicProd π e) := finite_cyclicProd π hπ e
  haveI : Finite (Module.End R (CyclicProd π e)) := by
    let emb : Module.End R (CyclicProd π e) → (CyclicProd π e → CyclicProd π e) :=
      fun A => A
    exact Finite.of_injective emb (by
      intro A B h
      dsimp [emb] at h
      apply LinearMap.ext
      intro x
      exact congrFun h x)
  haveI : Finite {A : Module.End R (CyclicProd π e) // Function.Bijective A} := by
    infer_instance
  haveI : Finite P := by infer_instance
  let f : {A : Module.End R (CyclicProd π e) // Function.Bijective A} → P :=
    fun A => ⟨redMat π e he A.1,
      redMat_blockTriangular π hπ e he A.1,
      (matrix_toLin'_bijective_iff_det_ne_zero (redMat π e he A.1)).mp
        (redMat_bijective_of_bijective π hπ e he A.1 A.2)⟩
  have hfib : ∀ M : P, Nat.card {A : {A : Module.End R (CyclicProd π e) //
      Function.Bijective A} // f A = M} =
      (Nat.card (DVRQuot π 1)) ^ (minSum e - allowedPairCount e) := by
    intro M
    let fibEquiv : {A : {A : Module.End R (CyclicProd π e) //
        Function.Bijective A} // f A = M} ≃
        {A0 : Module.End R (CyclicProd π e) // redMat π e he A0 = M.1} :=
      { toFun := fun A => ⟨A.1.1, congrArg Subtype.val A.2⟩
        invFun := fun B =>
          ⟨⟨B.1, (bijective_iff_redMat_bijective π hπ e he B.1).mpr (by
            rw [B.2]
            exact (matrix_toLin'_bijective_iff_det_ne_zero M.1).mpr M.2.2)⟩,
            by
              apply Subtype.ext
              exact B.2⟩
        left_inv := fun A => by
          apply Subtype.ext
          apply Subtype.ext
          rfl
        right_inv := fun B => by
          apply Subtype.ext
          rfl }
    rw [Nat.card_congr fibEquiv]
    exact card_redMat_fiber π hπ e he
      (exists_redMat_eq π hπ e he M.1 M.2.1)
  rw [Nat.card_congr (linearAutEquivBijectiveEnd π e)]
  exact nat_card_eq_mul_of_constant_fiber f
    ((Nat.card (DVRQuot π 1)) ^ (minSum e - allowedPairCount e)) hfib


/-- Number of allowed pairs with equal `e`-value. -/
private def eqPairCount {n : ℕ} (e : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if e i = e j then 1 else 0

/-- Sum of squares of level multiplicities. -/
private noncomputable def levelPairCount {n : ℕ} (e : Fin n → ℕ) : ℕ :=
  ∑ s : Fin (levelMax e + 1), (levelMult e s) ^ 2

/-- The cumulative multiplicity `μ'_s = #{i | s ≤ e i}`. -/
private noncomputable def muPrime {n : ℕ} (e : Fin n → ℕ) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => s ≤ e i)).card

/-- The number of indices with exact value `s`, i.e. `a_s = μ'_s - μ'_{s+1}`. -/
private noncomputable def aMult {n : ℕ} (e : Fin n → ℕ) (s : ℕ) : ℕ :=
  levelMult e s

lemma levelMult_eq_aMult {n : ℕ} (e : Fin n → ℕ) (s : ℕ) :
    levelMult e s = aMult e s := rfl

lemma muPrime_sub_muPrime_succ {n : ℕ} (e : Fin n → ℕ) (s : ℕ) :
    muPrime e s - muPrime e (s + 1) = aMult e s := by
  classical
  unfold muPrime aMult levelMult
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  have hsum : ∑ i : Fin n, (if s ≤ e i then 1 else 0) =
      ∑ i : Fin n,
        ((if s + 1 ≤ e i then 1 else 0) + (if e i = s then 1 else 0)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : s ≤ e i
    · rw [if_pos h]
      rcases eq_or_lt_of_le h with heq | hlt
      · have hnot : ¬ s + 1 ≤ e i := by omega
        have hEq : e i = s := heq.symm
        simp [hnot, hEq]
      · have hne : e i ≠ s := by omega
        have hsucc : s + 1 ≤ e i := hlt
        simp [hsucc, hne]
    · rw [if_neg h]
      have hnot : ¬ s + 1 ≤ e i := by omega
      have hne : e i ≠ s := by omega
      simp [hnot, hne]
  rw [hsum, Finset.sum_add_distrib]
  exact Nat.add_sub_cancel_left _ _

lemma allowedPairCount_eq_eqPair_add_offdiag {n : ℕ} (e : Fin n → ℕ) :
    allowedPairCount e = eqPairCount e + offdiagCount e := by
  classical
  unfold allowedPairCount eqPairCount offdiagCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hle : e i ≤ e j
  · rcases eq_or_lt_of_le hle with heq | hlt
    · simp [hle, heq.symm]
    · have hne : e i ≠ e j := ne_of_lt hlt
      simp [hle, hlt, hne]
  · have hnotlt : ¬ e i < e j := by omega
    have hne : e i ≠ e j := by omega
    simp [hle, hnotlt, hne]

lemma eqPairCount_eq_levelPairCount {n : ℕ} (e : Fin n → ℕ) :
    eqPairCount e = levelPairCount e := by
  classical
  unfold eqPairCount levelPairCount
  have hpair : ∀ i j : Fin n,
      (if e i = e j then (1 : ℕ) else 0) =
        ∑ s : Fin (levelMax e + 1),
          (if e i = s.val then 1 else 0) * (if e j = s.val then 1 else 0) := by
    intro i j
    by_cases h : e i = e j
    · rw [if_pos h]
      let s0 : Fin (levelMax e + 1) := levelOf e i
      have hEqLevel : levelOf e i = levelOf e j := by
        apply Fin.ext
        exact h
      rw [Finset.sum_eq_single s0]
      · simp [s0, hEqLevel, h, levelOf_val]
      · intro s _ hs
        have hne : e i ≠ s.val := by
          intro heq
          apply hs
          apply Fin.ext
          rw [levelOf_val, heq]
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ s0) hnot
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro s _
      by_cases hi : e i = s.val
      · have hj : e j ≠ s.val := by
          intro hj
          apply h
          rw [hi, hj]
        simp [hi, hj]
      · simp [hi]
  simp_rw [hpair]
  calc
    ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin (levelMax e + 1),
        (if e i = s.val then 1 else 0) * (if e j = s.val then 1 else 0)
        = ∑ i : Fin n, ∑ s : Fin (levelMax e + 1), ∑ j : Fin n,
            (if e i = s.val then 1 else 0) * (if e j = s.val then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.sum_comm]
    _ = ∑ s : Fin (levelMax e + 1), ∑ i : Fin n, ∑ j : Fin n,
            (if e i = s.val then 1 else 0) * (if e j = s.val then 1 else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ s : Fin (levelMax e + 1), levelMult e s ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro s _
          unfold levelMult
          rw [pow_two, Finset.card_filter, Finset.sum_mul_sum]

lemma eqPairCount_le_allowedPairCount {n : ℕ} (e : Fin n → ℕ) :
    eqPairCount e ≤ allowedPairCount e := by
  rw [allowedPairCount_eq_eqPair_add_offdiag]
  exact Nat.le_add_right _ _

lemma allowedPairCount_le_minSum {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    allowedPairCount e ≤ minSum e := by
  classical
  unfold allowedPairCount minSum
  refine Finset.sum_le_sum ?_
  intro i _
  refine Finset.sum_le_sum ?_
  intro j _
  by_cases h : e i ≤ e j
  · rw [if_pos h]
    exact le_min (he i) (he j)
  · rw [if_neg h]
    exact Nat.zero_le _

lemma exponent_identity {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    offdiagCount e + (minSum e - allowedPairCount e) =
      minSum e - levelPairCount e := by
  have hoff := allowedPairCount_eq_eqPair_add_offdiag e
  have heq := eqPairCount_eq_levelPairCount e
  have hle1 := eqPairCount_le_allowedPairCount e
  have hle2 := allowedPairCount_le_minSum e he
  omega

/-- **Main theorem: formula (7).** The automorphism group of the finite `R`-module
`∏ i, R / (π ^ e i)` has cardinality
`q ^ (E - ∑_s a_s^2) * ∏_s |GL_{a_s}(q)|`,
where `q = |R / (π)|`, `E = ∑_{i,j} min (e i) (e j)`, and
`a_s = μ'_s - μ'_{s+1} = #{i | e i = s}`. -/
theorem card_aut_cyclicProd (π : R) (hπ : Irreducible π) [Finite (DVRQuot π 1)]
    {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    Nat.card (CyclicProd π e ≃ₗ[R] CyclicProd π e) =
      (Nat.card (DVRQuot π 1)) ^
          (minSum e - ∑ s : Fin (levelMax e + 1), (aMult e s.val) ^ 2) *
        ∏ s : Fin (levelMax e + 1),
          ∏ i : Fin (aMult e s.val),
            ((Nat.card (DVRQuot π 1)) ^ (aMult e s.val) -
              (Nat.card (DVRQuot π 1)) ^ (i : ℕ)) := by
  classical
  have hmax : (Ideal.span ({π ^ 1} : Set R)).IsMaximal := by
    rw [pow_one]
    exact span_singleton_isMaximal π hπ
  letI hfield : Field (DVRQuot π 1) := Ideal.Quotient.field _
  haveI hfintype : Fintype (DVRQuot π 1) := Fintype.ofFinite _
  rw [card_aut_cyclicProd_mid π hπ e he]
  rw [card_parabolic_inv (DVRQuot π 1) e]
  rw [← Nat.card_eq_fintype_card]
  have hpow := exponent_identity e he
  have hlev : levelPairCount e = ∑ s : Fin (levelMax e + 1), (aMult e s.val) ^ 2 := by
    unfold levelPairCount aMult
    rfl
  rw [← hlev, ← hpow]
  rw [mul_assoc, mul_comm (∏ s : Fin (levelMax e + 1),
    ∏ i : Fin (levelMult e s.val), _), ← mul_assoc, ← pow_add]
  rfl

/-- Formula (7) written directly with `a_s = μ'_s - μ'_{s+1}`. -/
theorem card_aut_cyclicProd_muPrime (π : R) (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    Nat.card (CyclicProd π e ≃ₗ[R] CyclicProd π e) =
      (Nat.card (DVRQuot π 1)) ^
          (minSum e - ∑ s : Fin (levelMax e + 1),
            (muPrime e s.val - muPrime e (s.val + 1)) ^ 2) *
        ∏ s : Fin (levelMax e + 1),
          ∏ i : Fin (muPrime e s.val - muPrime e (s.val + 1)),
            ((Nat.card (DVRQuot π 1)) ^
                (muPrime e s.val - muPrime e (s.val + 1)) -
              (Nat.card (DVRQuot π 1)) ^ (i : ℕ)) := by
  let q := Nat.card (DVRQuot π 1)
  have hExp :
      (∑ s : Fin (levelMax e + 1), (aMult e s.val) ^ 2) =
        ∑ s : Fin (levelMax e + 1),
          (muPrime e s.val - muPrime e (s.val + 1)) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [muPrime_sub_muPrime_succ]
  have hProd :
      (∏ s : Fin (levelMax e + 1),
          ∏ i : Fin (aMult e s.val),
            (q ^ (aMult e s.val) - q ^ (i : ℕ))) =
        ∏ s : Fin (levelMax e + 1),
          ∏ i : Fin (muPrime e s.val - muPrime e (s.val + 1)),
            (q ^ (muPrime e s.val - muPrime e (s.val + 1)) - q ^ (i : ℕ)) := by
    refine Finset.prod_congr rfl ?_
    intro s _
    have hs : muPrime e s.val - muPrime e (s.val + 1) = aMult e s.val :=
      muPrime_sub_muPrime_succ e s.val
    rw [← hs]
  rw [card_aut_cyclicProd π hπ e he]
  change q ^ (minSum e - ∑ s : Fin (levelMax e + 1), (aMult e s.val) ^ 2) *
      (∏ s : Fin (levelMax e + 1),
        ∏ i : Fin (aMult e s.val), (q ^ (aMult e s.val) - q ^ (i : ℕ))) = _
  rw [hExp, hProd]


end AutCard


end H3Aut

/-!
# H3 Part E: partition-to-cyclic-product model and the type-sequence bridge

For a discrete valuation ring `R` with finite residue field and a partition
`partition : n.Partition`, sort the parts in nondecreasing order to obtain
`partitionLam partition : Fin (sortedParts partition).length → ℕ`.  We model the
partition module as the cyclic product `∏ i, R ⧸ (π ^ partitionLam partition i)`
and prove:

* positivity and sum of the sorted parts (`partitionLam_pos`, `partitionLam_sum`);
* the sorted partition module is definitionally the cyclic product
  (`partitionModule_eq_cyclicProd`);
* the type-entry formula
  `typeEntry π s (partitionModule π partition) = ∑ i, min s (partitionLam partition i)`;
* the type-sequence bridge
  `typeEntry π (s + 1) - typeEntry π s = #{i | s < partitionLam partition i}`,
  which is the `(s+1)`-st entry of the conjugate partition;
* the identification of this cardinality with the number of parts of
  `partition.parts` strictly larger than `s`.
-/

open scoped ENat
open Module

namespace H3Model

section CyclicQuotients

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (IsLocalRing.ResidueField R)]

/-- `R ⧸ (π ^ m)`, the cyclic `R`-module of length `m`. -/
private noncomputable abbrev Q (π : R) (m : ℕ) : Type _ :=
  R ⧸ Ideal.span ({π ^ m} : Set R)

private instance (π : R) (m : ℕ) : Module.Finite R (Q π m) :=
  Module.Finite.quotient R _

/-- The `π^s`-torsion submodule of `X`. -/
private def killed (π : R) (s : ℕ) (X : Type*) [AddCommGroup X] [Module R X] : Submodule R X :=
  LinearMap.ker ((LinearMap.lsmul R X) (π ^ s))

@[simp]
lemma mem_killed {π : R} {s : ℕ} {X : Type*} [AddCommGroup X] [Module R X] {x : X} :
    x ∈ killed π s X ↔ π ^ s • x = 0 := Iff.rfl

/-- The `π^s`-torsion submodule of `R ⧸ (π ^ m)` has length `min s m`. -/
theorem length_killed_cyclic {π : R} (hπ : Irreducible π) (s m : ℕ) :
    Module.length R (killed π s (Q π m)) = (min s m : ℕ∞) := by
  -- Multiplication by `π ^ max (m - s) 0` realizes `killed π s (Q π m)` as the image
  -- of `Q π (min s m)`.
  let f : R →ₗ[R] Q π m :=
    LinearMap.toSpanSingleton R (Q π m)
      (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ max (m - s) 0))
  have hf_apply : ∀ r : R, f r =
      r • (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ max (m - s) 0)) :=
    fun _ => rfl
  have hker : f.ker = Ideal.span ({π ^ min s m} : Set R) := by
    ext r
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
    have hz : f r = Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R))
        (r * π ^ max (m - s) 0) := by
      rw [hf_apply, Algebra.smul_def]
      change (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) r) *
        (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ max (m - s) 0)) = _
      rw [← map_mul]
    rw [hz, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    set d := max (m - s) 0 with hd_def
    have hdvd : π ^ m ∣ r * π ^ d ↔ π ^ min s m ∣ r := by
      by_cases h : s ≤ m
      · have hd : d = m - s := by simp [hd_def]
        have hm : m = s + (m - s) := by omega
        have hpow : π ^ m = π ^ s * π ^ (m - s) := by
          conv_lhs => rw [hm, pow_add]
        rw [hd, hpow, mul_dvd_mul_iff_right (pow_ne_zero (m - s) hπ.ne_zero),
          Nat.min_eq_left h]
      · have hm : m ≤ s := by omega
        have hd : d = 0 := by simp [hd_def, Nat.sub_eq_zero_of_le hm]
        rw [hd, pow_zero, mul_one, Nat.min_eq_right hm]
    exact hdvd
  have hrng : f.range = killed π s (Q π m) := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      rw [mem_killed, hf_apply]
      change π ^ s • (r • (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R))
        (π ^ max (m - s) 0))) = 0
      rw [smul_smul, Algebra.smul_def]
      change (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ s * r)) *
        (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ max (m - s) 0)) = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      set d := max (m - s) 0 with hd_def
      by_cases h : s ≤ m
      · have hd : d = m - s := by simp [hd_def]
        have hm : m = s + (m - s) := by omega
        have hpow : π ^ m = π ^ s * π ^ (m - s) := by
          conv_lhs => rw [hm, pow_add]
        rw [hd, hpow]
        exact ⟨r, by ring⟩
      · have hm : m ≤ s := by omega
        have hd : d = 0 := by simp [hd_def, Nat.sub_eq_zero_of_le hm]
        rw [hd, pow_zero, mul_one]
        exact dvd_mul_of_dvd_left (pow_dvd_pow π hm) r
    · intro hx
      rw [mem_killed] at hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span ({π ^ m} : Set R)) x
      have hdiv : π ^ m ∣ π ^ s * a := by
        rw [Algebra.smul_def] at hx
        change (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ s)) *
          (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) a) = 0 at hx
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
        exact hx
      by_cases h : s ≤ m
      · have hm : m = s + (m - s) := by omega
        rw [hm, pow_add] at hdiv
        rw [mul_dvd_mul_iff_left (pow_ne_zero s hπ.ne_zero)] at hdiv
        obtain ⟨r, rfl⟩ := hdiv
        refine ⟨r, ?_⟩
        rw [hf_apply, Algebra.smul_def]
        change (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) r) *
          (Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ max (m - s) 0)) =
          Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set R)) (π ^ (m - s) * r)
        have hd : max (m - s) 0 = m - s := by simp
        rw [hd, ← map_mul, mul_comm]
      · have hm : m ≤ s := by omega
        refine ⟨a, ?_⟩
        rw [hf_apply, Algebra.smul_def]
        have hd : max (m - s) 0 = 0 := by simp [Nat.sub_eq_zero_of_le hm]
        rw [hd, pow_zero, map_one, mul_one]
        rfl
  have eker : Q π (min s m) ≃ₗ[R] R ⧸ f.ker :=
    Submodule.quotEquivOfEq (Ideal.span ({π ^ min s m} : Set R) : Submodule R R) f.ker
      hker.symm
  have erng : (R ⧸ f.ker) ≃ₗ[R] killed π s (Q π m) :=
    (LinearMap.quotKerEquivRange f).trans
      (LinearEquiv.ofEq f.range (killed π s (Q π m)) hrng)
  have e : Q π (min s m) ≃ₗ[R] killed π s (Q π m) := eker.trans erng
  rw [← LinearEquiv.length_eq e]
  have hspan : Ideal.span ({π ^ min s m} : Set R) =
      IsLocalRing.maximalIdeal R ^ (min s m) := by
    rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]
  have eQ : Q π (min s m) ≃ₗ[R] R ⧸ IsLocalRing.maximalIdeal R ^ (min s m) :=
    Submodule.quotEquivOfEq _ _ hspan
  rw [LinearEquiv.length_eq eQ, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  by_cases h : s ≤ m
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right (le_of_not_ge h), min_eq_right (by exact_mod_cast le_of_not_ge h)]

end CyclicQuotients

section CyclicProducts

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (IsLocalRing.ResidueField R)]

/-- A finite product of cyclic modules `R ⧸ (π ^ e i)`. -/
private noncomputable abbrev CyclicProd (π : R) {n : ℕ} (e : Fin n → ℕ) : Type _ :=
  (i : Fin n) → Q π (e i)

/-- Taking `π^s`-torsion commutes with finite products. -/
private noncomputable def killed_pi_equiv (π : R) (s : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    killed π s (CyclicProd π e) ≃ₗ[R] (i : Fin n) → killed π s (Q π (e i)) where
  toFun x := fun i =>
    ⟨x.1 i, by
      have hx : π ^ s • x.1 = 0 := x.2
      have hxi : π ^ s • x.1 i = 0 := by
        simpa using congrFun hx i
      simpa using hxi⟩
  invFun y :=
    ⟨fun i => (y i).1, by
      have hy : π ^ s • (fun i => (y i).1) = 0 := by
        funext i
        have hi : π ^ s • (y i).1 = 0 := (y i).2
        simpa using hi
      simpa using hy⟩
  map_add' x y := by ext i <;> rfl
  map_smul' c x := by ext i <;> rfl
  left_inv x := by ext i <;> rfl
  right_inv y := by ext i <;> rfl

lemma length_killed_cyclicProd (π : R) (hπ : Irreducible π) (s : ℕ) {n : ℕ}
    (e : Fin n → ℕ) :
    Module.length R (killed π s (CyclicProd π e)) =
      ∑ i : Fin n, (min s (e i) : ℕ∞) := by
  rw [LinearEquiv.length_eq (killed_pi_equiv π s e)]
  rw [Module.length_pi_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact length_killed_cyclic hπ s (e i)

/-- The type entry `t_s` of a module `X`: the length of its `π^s`-torsion submodule. -/
private noncomputable def typeEntry (π : R) (s : ℕ) (X : Type*)
    [AddCommGroup X] [Module R X] : ℕ :=
  (Module.length R (killed π s X)).toNat

/-- For a cyclic product, `typeEntry` is the sum of the truncated exponents. -/
theorem typeEntry_cyclicProd (π : R) (hπ : Irreducible π) (s : ℕ) {n : ℕ}
    (e : Fin n → ℕ) :
    typeEntry π s (CyclicProd π e) = ∑ i : Fin n, min s (e i) := by
  unfold typeEntry
  rw [length_killed_cyclicProd π hπ s e]
  rw [ENat.toNat_sum (s := Finset.univ)
    (f := fun i : Fin n => (min s (e i) : ℕ∞))
    (by intro i _; exact ENat.natCast_ne_top (min s (e i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : s ≤ e i
  · rw [min_eq_left (by exact_mod_cast h), min_eq_left h]
    exact ENat.toNat_natCast _
  · have he : e i ≤ s := le_of_not_ge h
    rw [min_eq_right (by exact_mod_cast he), min_eq_right he]
    exact ENat.toNat_natCast _

end CyclicProducts

section PartitionBridge

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (IsLocalRing.ResidueField R)]

/-- The parts of a partition sorted in nondecreasing order. -/
private def sortedParts {n : ℕ} (partition : n.Partition) : List ℕ :=
  partition.parts.sort (· ≤ ·)

/-- The sequence of parts `λ_i` of `partition`, indexed by its number of parts. -/
private def partitionLam {n : ℕ} (partition : n.Partition) :
    Fin (sortedParts partition).length → ℕ :=
  fun i => (sortedParts partition).get i

/-- The partition module `∏ i, R ⧸ (π ^ λ_i)`. -/
private noncomputable abbrev partitionModule (π : R) {n : ℕ} (partition : n.Partition) : Type _ :=
  (i : Fin (sortedParts partition).length) →
    R ⧸ Ideal.span ({π ^ partitionLam partition i} : Set R)

lemma partitionLam_pos {n : ℕ} (partition : n.Partition)
    (i : Fin (sortedParts partition).length) : 1 ≤ partitionLam partition i := by
  have h1 : partitionLam partition i ∈ sortedParts partition := List.get_mem _ _
  have h2 : partitionLam partition i ∈ partition.parts := by
    rw [sortedParts] at h1
    exact (Multiset.mem_sort (s := partition.parts) (r := (· ≤ ·))).mp h1
  exact Nat.succ_le_of_lt (partition.parts_pos h2)

lemma partitionLam_sum {n : ℕ} (partition : n.Partition) :
    (∑ i : Fin (sortedParts partition).length, partitionLam partition i) = n := by
  have hof : List.ofFn (partitionLam partition) = sortedParts partition :=
    List.ofFn_get (sortedParts partition)
  calc
    (∑ i : Fin (sortedParts partition).length, partitionLam partition i)
        = (List.ofFn (partitionLam partition)).sum := (List.sum_ofFn).symm
    _ = (sortedParts partition).sum := by rw [hof]
    _ = ((sortedParts partition : List ℕ) : Multiset ℕ).sum :=
        (Multiset.sum_coe (sortedParts partition)).symm
    _ = partition.parts.sum := by
        rw [sortedParts, Multiset.sort_eq]
    _ = n := partition.parts_sum

/-- The sorted partition module is definitionally the cyclic product with exponents `λ_i`. -/
theorem partitionModule_eq_cyclicProd (π : R) {n : ℕ} (partition : n.Partition) :
    partitionModule π partition = CyclicProd π (partitionLam partition) := rfl

/-- The type-entry formula for the partition module. -/
theorem typeEntry_partitionModule (π : R) (hπ : Irreducible π) (s : ℕ) {n : ℕ}
    (partition : n.Partition) :
    typeEntry π s (partitionModule π partition) =
      ∑ i : Fin (sortedParts partition).length, min s (partitionLam partition i) := by
  exact typeEntry_cyclicProd π hπ s (partitionLam partition)

/-- Elementary computation of `min (s+1) l - min s l`. -/
lemma min_succ_sub_min (s l : ℕ) :
    min (s + 1) l - min s l = if s < l then 1 else 0 := by
  by_cases h : s < l
  · have hs1 : s + 1 ≤ l := h
    have hs : s ≤ l := le_of_lt h
    rw [min_eq_left hs1, min_eq_left hs, if_pos h]
    omega
  · have hl : l ≤ s := by omega
    rw [min_eq_right hl, min_eq_right (hl.trans (Nat.le_succ s)), if_neg h]
    exact Nat.sub_self l

/-- The `(s+1)`-st conjugate partition entry: the number of parts `λ_i` with `s < λ_i`. -/
private def conjugateEntry {n : ℕ} (partition : n.Partition) (s : ℕ) : ℕ :=
  Fintype.card {i : Fin (sortedParts partition).length // s < partitionLam partition i}

/-- The type-sequence bridge:
`t_{s+1} - t_s` equals the number of partition parts strictly larger than `s`. -/
theorem typeEntry_partition_succ_sub (π : R) (hπ : Irreducible π) (s : ℕ) {n : ℕ}
    (partition : n.Partition) :
    typeEntry π (s + 1) (partitionModule π partition) -
        typeEntry π s (partitionModule π partition) =
      Fintype.card {i : Fin (sortedParts partition).length //
        s < partitionLam partition i} := by
  rw [typeEntry_partitionModule π hπ (s + 1) partition,
    typeEntry_partitionModule π hπ s partition]
  have hle : ∀ i : Fin (sortedParts partition).length,
      min s (partitionLam partition i) ≤ min (s + 1) (partitionLam partition i) :=
    fun i => min_le_min (Nat.le_succ s) le_rfl
  rw [← Finset.sum_tsub_distrib (s := Finset.univ)
    (f := fun i : Fin (sortedParts partition).length =>
      min (s + 1) (partitionLam partition i))
    (g := fun i : Fin (sortedParts partition).length =>
      min s (partitionLam partition i))
    (by intro i _; exact hle i)]
  rw [Finset.sum_congr rfl (fun i _ => min_succ_sub_min s (partitionLam partition i))]
  rw [Fintype.card_subtype]
  have hcard : ({x : Fin (sortedParts partition).length |
      s < partitionLam partition x} : Finset (Fin (sortedParts partition).length)).card =
      ∑ i : Fin (sortedParts partition).length,
        if s < partitionLam partition i then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hcard]

/-- The same bridge, phrased with `conjugateEntry`. -/
theorem typeEntry_partition_succ_sub_eq_conjugateEntry (π : R) (hπ : Irreducible π)
    (s : ℕ) {n : ℕ} (partition : n.Partition) :
    typeEntry π (s + 1) (partitionModule π partition) -
        typeEntry π s (partitionModule π partition) =
      conjugateEntry partition s := by
  rw [typeEntry_partition_succ_sub π hπ s partition]
  rfl

lemma sum_indicator_get_eq_countP (l : List ℕ) (s : ℕ) :
    (∑ i : Fin l.length, if s < l.get i then (1 : ℕ) else 0) =
      l.countP (fun x => decide (s < x)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      change (∑ i : Fin (l.length + 1),
        if s < (a :: l).get i then (1 : ℕ) else 0) =
          List.countP (fun x => decide (s < x)) (a :: l)
      rw [Fin.sum_univ_succ]
      change ((if s < a then (1 : ℕ) else 0) +
        ∑ i : Fin l.length, if s < l.get i then 1 else 0) =
        List.countP (fun x => decide (s < x)) (a :: l)
      rw [ih, List.countP_cons]
      by_cases h : s < a
      · simp [h, add_comm]
      · simp [h]

lemma list_countP_eq_card_get (l : List ℕ) (s : ℕ) :
    Fintype.card {i : Fin l.length // s < l.get i} =
      l.countP (fun x => decide (s < x)) := by
  rw [Fintype.card_subtype]
  have hcard : ({x : Fin l.length | s < l.get x} : Finset (Fin l.length)).card =
      ∑ i : Fin l.length, if s < l.get i then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hcard]
  exact sum_indicator_get_eq_countP l s

/-- The conjugate entry equals the number of parts of `partition.parts` above `s`. -/
theorem conjugateEntry_eq_parts_countP {n : ℕ} (partition : n.Partition) (s : ℕ) :
    conjugateEntry partition s =
      Multiset.countP (fun x => s < x) partition.parts := by
  have hcard : conjugateEntry partition s =
      (sortedParts partition).countP (fun x => decide (s < x)) := by
    exact list_countP_eq_card_get (sortedParts partition) s
  have hcoe : (sortedParts partition : Multiset ℕ) = partition.parts := by
    rw [sortedParts]
    exact Multiset.sort_eq (s := partition.parts) (r := (· ≤ ·))
  rw [hcard, ← hcoe]
  exact (Multiset.coe_countP (fun x => s < x) (sortedParts partition)).symm

/-- Corollary in terms of the multiset filter cardinality. -/
theorem conjugateEntry_eq_parts_filter_card {n : ℕ} (partition : n.Partition) (s : ℕ) :
    conjugateEntry partition s =
      (partition.parts.filter (fun x => s < x)).card := by
  rw [conjugateEntry_eq_parts_countP, Multiset.countP_eq_card_filter]

/-- Rearrangement of the type-sequence bridge as a difference of type entries. -/
theorem typeEntry_partition_succ_sub_eq_parts_countP (π : R) (hπ : Irreducible π)
    (s : ℕ) {n : ℕ} (partition : n.Partition) :
    typeEntry π (s + 1) (partitionModule π partition) -
        typeEntry π s (partitionModule π partition) =
      Multiset.countP (fun x => s < x) partition.parts := by
  rw [typeEntry_partition_succ_sub_eq_conjugateEntry π hπ s partition,
    conjugateEntry_eq_parts_countP]

/-! ### The empty partition (`n = 0`) -/

theorem sortedParts_zero (partition : (0 : ℕ).Partition) :
    sortedParts partition = [] := by
  simp [sortedParts, Nat.Partition.partition_zero_parts]

theorem partitionLam_sum_zero (partition : (0 : ℕ).Partition) :
    (∑ i : Fin (sortedParts partition).length, partitionLam partition i) = 0 := by
  simpa using partitionLam_sum partition

theorem typeEntry_partitionModule_zero (π : R) (hπ : Irreducible π) (s : ℕ)
    (partition : (0 : ℕ).Partition) :
    typeEntry π s (partitionModule π partition) = 0 := by
  rw [typeEntry_partitionModule π hπ s partition]
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  simp [sortedParts_zero partition] at hi

theorem typeEntry_partition_zero_diff (π : R) (hπ : Irreducible π) (s : ℕ)
    (partition : (0 : ℕ).Partition) :
    typeEntry π (s + 1) (partitionModule π partition) -
        typeEntry π s (partitionModule π partition) = 0 := by
  rw [typeEntry_partitionModule_zero π hπ (s + 1) partition,
    typeEntry_partitionModule_zero π hπ s partition]

end PartitionBridge

end H3Model

/-!
# H3 Part J: reconstruct partition exponents from a conjugate sequence

Given a nonincreasing sequence `mu : ℕ → ℕ` eventually zero past `L`, the conjugate
partition (with parts indexed by `j : Fin (mu 1)`) has exponent vector

`eOfMu L mu j = #{s ∈ {1, …, L} | j < mu s}`.

This file proves:

* `eOfMu_pos` — every exponent is positive;
* `eOfMu_le` — every exponent is at most `L`;
* `le_eOfMu_iff` — `s ≤ eOfMu L mu j ↔ j < mu s` (for `1 ≤ s`);
* `card_filter_eOfMu_eq` — the number of parts `j` with `s ≤ eOfMu L mu j` is `mu s`,
  i.e. `mu` is the conjugate sequence of the reconstructed exponent vector.
-/

namespace H3Conj


/-- The exponent vector of the partition whose conjugate sequence is `mu`. -/
private noncomputable def eOfMu (L : ℕ) (mu : ℕ → ℕ) (j : Fin (mu 1)) : ℕ :=
  ((Finset.Icc 1 L).filter (fun s => (j : ℕ) < mu s)).card

/-- A nonincreasing sequence on positive indices is antitone there. -/
lemma mu_anti {mu : ℕ → ℕ}
    (hdec : ∀ s, 1 ≤ s → mu (s + 1) ≤ mu s) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) : mu b ≤ mu a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
      exact (hdec b (le_trans ha hab)).trans ih

/-- Every exponent reconstructed from a conjugate sequence is positive. -/
lemma eOfMu_pos (L : ℕ) (mu : ℕ → ℕ)
    (hdec : ∀ s, 1 ≤ s → mu (s + 1) ≤ mu s)
    (hL : ∀ s, L < s → mu s = 0) (j : Fin (mu 1)) :
    1 ≤ eOfMu L mu j := by
  have hLpos : 1 ≤ L := by
    by_contra h
    have hmu1 : mu 1 = 0 := hL 1 (by omega)
    have : (j : ℕ) < 0 := by simpa [hmu1] using j.isLt
    omega
  unfold eOfMu
  have hpos : 0 < ((Finset.Icc 1 L).filter (fun s => (j : ℕ) < mu s)).card :=
    Finset.card_pos.mpr ⟨1, by simp [hLpos, j.isLt]⟩
  omega

/-- Every exponent reconstructed from a conjugate sequence is at most `L`. -/
lemma eOfMu_le (L : ℕ) (mu : ℕ → ℕ)
    (hdec : ∀ s, 1 ≤ s → mu (s + 1) ≤ mu s)
    (hL : ∀ s, L < s → mu s = 0) (j : Fin (mu 1)) :
    eOfMu L mu j ≤ L := by
  unfold eOfMu
  calc ((Finset.Icc 1 L).filter (fun s => (j : ℕ) < mu s)).card
      ≤ (Finset.Icc 1 L).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = L := by simp

/-- The defining equivalence between exponent cuts and the conjugate sequence. -/
lemma le_eOfMu_iff (L : ℕ) (mu : ℕ → ℕ)
    (hdec : ∀ s, 1 ≤ s → mu (s + 1) ≤ mu s)
    (hL : ∀ s, L < s → mu s = 0) {s : ℕ} (hs : 1 ≤ s) (j : Fin (mu 1)) :
    s ≤ eOfMu L mu j ↔ (j : ℕ) < mu s := by
  classical
  set F := (Finset.Icc 1 L).filter (fun t => (j : ℕ) < mu t) with hFdef
  have hLpos : 1 ≤ L := by
    by_contra h
    have hmu1 : mu 1 = 0 := hL 1 (by omega)
    have : (j : ℕ) < 0 := by simpa [hmu1] using j.isLt
    omega
  have h1F : 1 ∈ F := by
    simp [hFdef, hLpos, j.isLt]
  have hmem_pos : ∀ t ∈ F, 1 ≤ t := by
    intro t ht
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
  have hinit : ∀ {t u : ℕ}, 1 ≤ u → u ≤ t → t ∈ F → u ∈ F := by
    intro t u hu hut ht
    obtain ⟨htIcc, htmu⟩ := Finset.mem_filter.mp ht
    have htL : t ≤ L := (Finset.mem_Icc.mp htIcc).2
    have huL : u ≤ L := le_trans hut htL
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hu, huL⟩, lt_of_lt_of_le htmu (mu_anti hdec hu hut)⟩
  have hne : F.Nonempty := ⟨1, h1F⟩
  set m := F.max' hne with hmdef
  have hmF : m ∈ F := Finset.max'_mem F _
  have hF_eq : F = Finset.Icc 1 m := by
    apply Finset.Subset.antisymm
    · intro t ht
      exact Finset.mem_Icc.mpr ⟨hmem_pos t ht, Finset.le_max' F t ht⟩
    · intro u hu
      obtain ⟨hu1, hum⟩ := Finset.mem_Icc.mp hu
      exact hinit hu1 hum hmF
  have hcard : eOfMu L mu j = m := by
    unfold eOfMu
    rw [← hFdef, hF_eq]
    simp
  rw [hcard]
  constructor
  · intro hsm
    have hsF : s ∈ F := by
      rw [hF_eq]
      exact Finset.mem_Icc.mpr ⟨hs, hsm⟩
    exact (Finset.mem_filter.mp hsF).2
  · intro hlt
    have hsF : s ∈ F := by
      have hsL : s ≤ L := by
        by_contra h
        have hLs : L < s := by omega
        have : mu s = 0 := hL s hLs
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs, hsL⟩, hlt⟩
    rw [hF_eq] at hsF
    exact (Finset.mem_Icc.mp hsF).2

/-- The conjugate sequence of `eOfMu` recovers `mu`. -/
theorem card_filter_eOfMu_eq (L : ℕ) (mu : ℕ → ℕ)
    (hdec : ∀ s, 1 ≤ s → mu (s + 1) ≤ mu s)
    (hL : ∀ s, L < s → mu s = 0) {s : ℕ} (hs : 1 ≤ s) :
    (Finset.univ.filter (fun j : Fin (mu 1) => s ≤ eOfMu L mu j)).card = mu s := by
  classical
  have hle : mu s ≤ mu 1 := mu_anti hdec (Nat.le_refl 1) hs
  have hfilter :
      (Finset.univ.filter (fun j : Fin (mu 1) => s ≤ eOfMu L mu j)) =
        Finset.univ.filter (fun j : Fin (mu 1) => (j : ℕ) < mu s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_eOfMu_iff L mu hdec hL hs j
  rw [hfilter]
  have himg :
      (Finset.univ.filter (fun j : Fin (mu 1) => (j : ℕ) < mu s)) =
        (Finset.univ : Finset (Fin (mu s))).image
          (fun k : Fin (mu s) =>
            (⟨(k : ℕ), lt_of_lt_of_le k.isLt hle⟩ : Fin (mu 1))) := by
    ext j
    constructor
    · intro hj
      have hjlt : (j : ℕ) < mu s := (Finset.mem_filter.mp hj).2
      refine Finset.mem_image.mpr ⟨⟨(j : ℕ), hjlt⟩, Finset.mem_univ _, ?_⟩
      ext
      rfl
    · intro hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact Fin.ext (by simpa using congrArg Fin.val h)

/-- Packaged positivity and conjugate-recovery statement. -/
theorem eOfMu_positive_and_conjugate (L : ℕ) (mu : ℕ → ℕ)
    (hdec : ∀ s, 1 ≤ s → mu (s + 1) ≤ mu s)
    (hL : ∀ s, L < s → mu s = 0) :
    (∀ j : Fin (mu 1), 1 ≤ eOfMu L mu j) ∧
      (∀ {s : ℕ}, 1 ≤ s →
        (Finset.univ.filter (fun j : Fin (mu 1) => s ≤ eOfMu L mu j)).card = mu s) := by
  exact ⟨eOfMu_pos L mu hdec hL, fun hs => card_filter_eOfMu_eq L mu hdec hL hs⟩

end H3Conj

namespace H3Hall


private lemma gaussBinom_eq_of_card_eq_aux {F : Type u} {K : Type v}
    [Field F] [Fintype F] [Field K] [Fintype K]
    (hq : Nat.card F = Nat.card K) (n w : ℕ) :
    gaussBinom (F := F) n w = gaussBinom (F := K) n w := by
  by_cases hw : w ≤ n
  · have hq2 : 2 ≤ Nat.card F := by
      rw [Nat.card_eq_fintype_card]
      have := Fintype.one_lt_card (α := F)
      omega
    have hF := gaussBinom_mul_prod (F := F) n w hw
    have hK := gaussBinom_mul_prod (F := K) n w hw
    have hD : (∏ i : Fin w, (Nat.card F ^ w - Nat.card F ^ (i : ℕ))) =
        ∏ i : Fin w, (Nat.card K ^ w - Nat.card K ^ (i : ℕ)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hq]
    have hN : (∏ i : Fin w, (Nat.card F ^ n - Nat.card F ^ (i : ℕ))) =
        ∏ i : Fin w, (Nat.card K ^ n - Nat.card K ^ (i : ℕ)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hq]
    have hDpos : 0 < ∏ i : Fin w, (Nat.card F ^ w - Nat.card F ^ (i : ℕ)) := by
      apply Finset.prod_pos
      intro i _
      apply Nat.sub_pos_of_lt
      exact Nat.pow_lt_pow_right (by omega : 1 < Nat.card F) i.isLt
    apply Nat.mul_right_cancel hDpos
    rw [hF, hD, hK, hN]
  · have hwn : n < w := Nat.lt_of_not_le hw
    have h0 : gaussBinom (F := F) n w = 0 := by
      rw [gaussBinom, Nat.card_eq_zero]
      refine Or.inl ⟨fun ⟨W, hW⟩ => ?_⟩
      have hle : finrank F W ≤ n := by
        have h := Submodule.finrank_le W
        rwa [Module.finrank_fin_fun] at h
      omega
    have h1 : gaussBinom (F := K) n w = 0 := by
      rw [gaussBinom, Nat.card_eq_zero]
      refine Or.inl ⟨fun ⟨W, hW⟩ => ?_⟩
      have hle : finrank K W ≤ n := by
        have h := Submodule.finrank_le W
        rwa [Module.finrank_fin_fun] at h
      omega
    rw [h0, h1]

lemma gaussBinom_eq_of_card_eq {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    (hq : Nat.card F = Nat.card K) (n w : ℕ) :
    gaussBinom (F := F) n w = gaussBinom (F := K) n w :=
  gaussBinom_eq_of_card_eq_aux hq n w

lemma gaussBinom_eq_of_card_eq' {F : Type u} {K : Type v}
    [Field F] [Fintype F] [Field K] [Fintype K]
    (hq : Nat.card F = Nat.card K) (n w : ℕ) :
    gaussBinom (F := F) n w = gaussBinom (F := K) n w :=
  gaussBinom_eq_of_card_eq_aux hq n w

lemma hallQuotientTerm_eq_of_card_eq {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    (hq : Nat.card F = Nat.card K) {L : ℕ} (m w : Fin L → ℕ) :
    hallQuotientTerm (F := F) m w = hallQuotientTerm (F := K) m w := by
  unfold hallQuotientTerm
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussBinom_eq_of_card_eq hq (m i) (w i), hq]

lemma hallSubmoduleTerm_eq_of_card_eq {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    (hq : Nat.card F = Nat.card K) {L : ℕ} (m a : Fin L → ℕ) :
    hallSubmoduleTerm (F := F) m a = hallSubmoduleTerm (F := K) m a := by
  unfold hallSubmoduleTerm
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussBinom_eq_of_card_eq hq (m i) (a i), hq]

end H3Hall

namespace H3Aut

variable {R : Type u} [CommRing R]

section AutCard

open scoped Classical

variable [IsDomain R] [IsDiscreteValuationRing R]

/-! ### Formula (7) in conjugate (`muPrime`) coordinates -/

lemma sum_Icc_one_eq_sum_range_add_one {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (L : ℕ) :
    (∑ s ∈ Finset.Icc 1 L, f s) = ∑ k ∈ Finset.range L, f (k + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
      have hIcc : Finset.Icc 1 (L + 1) =
          insert (L + 1) (Finset.Icc 1 L) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : (L + 1) ∉ Finset.Icc 1 L := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_range_succ, add_comm]

lemma prod_Icc_one_eq_prod_range_add_one {α : Type*} [CommMonoid α]
    (f : ℕ → α) (L : ℕ) :
    (∏ s ∈ Finset.Icc 1 L, f s) = ∏ k ∈ Finset.range L, f (k + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
      have hIcc : Finset.Icc 1 (L + 1) =
          insert (L + 1) (Finset.Icc 1 L) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : (L + 1) ∉ Finset.Icc 1 L := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.prod_insert hnot, ih, Finset.prod_range_succ, mul_comm]

lemma sum_fin_eq_zero_add_sum_Icc {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (L : ℕ) :
    (∑ s : Fin (L + 1), f s.val) = f 0 + ∑ s ∈ Finset.Icc 1 L, f s := by
  rw [Fin.sum_univ_succ, sum_Icc_one_eq_sum_range_add_one]
  congr 1
  rw [Finset.sum_range (f := fun k => f (k + 1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.val_succ]

lemma prod_fin_eq_zero_mul_prod_Icc {α : Type*} [CommMonoid α]
    (f : ℕ → α) (L : ℕ) :
    (∏ s : Fin (L + 1), f s.val) = f 0 * ∏ s ∈ Finset.Icc 1 L, f s := by
  rw [Fin.prod_univ_succ, prod_Icc_one_eq_prod_range_add_one]
  congr 1
  rw [Finset.prod_range (f := fun k => f (k + 1))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fin.val_succ]

lemma aMult_zero_eq_zero {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    aMult e 0 = 0 := by
  classical
  unfold aMult levelMult
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have := he i
  omega

/-- The exponent `E_μ = ∑ᵢ∑ⱼ min(eᵢ,eⱼ)` in conjugate coordinates:
`E_μ = ∑_{s=1}^{L} (μ'_s)^2` where `μ'_s = #{i | s ≤ eᵢ}`. -/
theorem minSum_eq_sum_muPrime_sq {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    minSum e = ∑ s ∈ Finset.Icc 1 (levelMax e), (muPrime e s) ^ 2 := by
  classical
  let A : Fin n → ℕ → ℕ := fun i s => if s ≤ e i then (1 : ℕ) else 0
  have hterm : ∀ i j : Fin n,
      min (e i) (e j) =
        ∑ s ∈ Finset.Icc 1 (levelMax e), A i s * A j s := by
    intro i j
    set m := min (e i) (e j) with hm
    have hmL : m ≤ levelMax e := le_trans (min_le_left _ _) (le_levelMax e i)
    have hprod : ∀ s, A i s * A j s = if s ≤ m then (1 : ℕ) else 0 := by
      intro s
      by_cases h : s ≤ m
      · have hi : s ≤ e i := le_trans h (min_le_left _ _)
        have hj : s ≤ e j := le_trans h (min_le_right _ _)
        simp [A, h, hi, hj]
      · have h' : ¬ (s ≤ e i ∧ s ≤ e j) := by
          intro ⟨hi, hj⟩
          exact h (le_min hi hj)
        by_cases hi : s ≤ e i <;> by_cases hj : s ≤ e j <;>
          simp [A, h, hi, hj] at h' ⊢
    simp_rw [hprod]
    rw [← Finset.card_filter]
    have hfilt : (Finset.Icc 1 (levelMax e)).filter (fun s => s ≤ m) =
        Finset.Icc 1 m := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  unfold minSum muPrime
  simp_rw [hterm]
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        ∑ s ∈ Finset.Icc 1 (levelMax e), A i s * A j s)
        = ∑ i : Fin n, ∑ s ∈ Finset.Icc 1 (levelMax e),
            ∑ j : Fin n, A i s * A j s := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ s ∈ Finset.Icc 1 (levelMax e),
            ∑ i : Fin n, ∑ j : Fin n, A i s * A j s := by
          rw [Finset.sum_comm]
    _ = ∑ s ∈ Finset.Icc 1 (levelMax e),
            (∑ i : Fin n, A i s) * (∑ j : Fin n, A j s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul_sum]
    _ = ∑ s ∈ Finset.Icc 1 (levelMax e),
            (Finset.univ.filter (fun i : Fin n => s ≤ e i)).card ^ 2 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [sq]
          congr 1
          rw [Finset.card_filter]
          simp [A]

/-- **Formula (7) in conjugate coordinates.** Writing `μ'_s = #{i | s ≤ eᵢ}`,
`|Aut(∏ R/(π^{eᵢ}))| = q ^ (∑_{s=1}^L (μ'_s)^2 - ∑_{s=1}^L (μ'_s - μ'_{s+1})^2)
  * ∏_{s=1}^L ∏_{i < μ'_s - μ'_{s+1}} (q^{μ'_s - μ'_{s+1}} - q^i)`. -/
theorem card_aut_cyclicProd_conjugate (π : R) (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, 1 ≤ e i) :
    Nat.card (CyclicProd π e ≃ₗ[R] CyclicProd π e) =
      (Nat.card (DVRQuot π 1)) ^
          ((∑ s ∈ Finset.Icc 1 (levelMax e), (muPrime e s) ^ 2) -
            ∑ s ∈ Finset.Icc 1 (levelMax e),
              (muPrime e s - muPrime e (s + 1)) ^ 2) *
        ∏ s ∈ Finset.Icc 1 (levelMax e),
          ∏ i : Fin (muPrime e s - muPrime e (s + 1)),
            ((Nat.card (DVRQuot π 1)) ^ (muPrime e s - muPrime e (s + 1)) -
              (Nat.card (DVRQuot π 1)) ^ (i : ℕ)) := by
  classical
  have hmin : minSum e =
      ∑ s ∈ Finset.Icc 1 (levelMax e), (muPrime e s) ^ 2 :=
    minSum_eq_sum_muPrime_sq e he
  have hzero : aMult e 0 = 0 := aMult_zero_eq_zero e he
  have hsum : (∑ s : Fin (levelMax e + 1), (aMult e s.val) ^ 2) =
      ∑ s ∈ Finset.Icc 1 (levelMax e),
        (muPrime e s - muPrime e (s + 1)) ^ 2 := by
    rw [sum_fin_eq_zero_add_sum_Icc (fun s => (aMult e s) ^ 2) (levelMax e), hzero]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [muPrime_sub_muPrime_succ]
  have hprod :
      (∏ s : Fin (levelMax e + 1),
          ∏ i : Fin (aMult e s.val),
            ((Nat.card (DVRQuot π 1)) ^ (aMult e s.val) -
              (Nat.card (DVRQuot π 1)) ^ (i : ℕ))) =
        ∏ s ∈ Finset.Icc 1 (levelMax e),
          ∏ i : Fin (muPrime e s - muPrime e (s + 1)),
            ((Nat.card (DVRQuot π 1)) ^ (muPrime e s - muPrime e (s + 1)) -
              (Nat.card (DVRQuot π 1)) ^ (i : ℕ)) := by
    let F : ℕ → ℕ := fun s =>
      ∏ i : Fin (aMult e s),
        ((Nat.card (DVRQuot π 1)) ^ (aMult e s) -
          (Nat.card (DVRQuot π 1)) ^ (i : ℕ))
    change (∏ s : Fin (levelMax e + 1), F s.val) =
      ∏ s ∈ Finset.Icc 1 (levelMax e),
        ∏ i : Fin (muPrime e s - muPrime e (s + 1)),
          ((Nat.card (DVRQuot π 1)) ^ (muPrime e s - muPrime e (s + 1)) -
            (Nat.card (DVRQuot π 1)) ^ (i : ℕ))
    have hF0 : F 0 = 1 := by
      show (∏ i : Fin (aMult e 0),
        ((Nat.card (DVRQuot π 1)) ^ (aMult e 0) -
          (Nat.card (DVRQuot π 1)) ^ (i : ℕ))) = 1
      rw [hzero]
      simp
    rw [prod_fin_eq_zero_mul_prod_Icc F (levelMax e), hF0, one_mul]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hs : muPrime e s - muPrime e (s + 1) = aMult e s :=
      muPrime_sub_muPrime_succ e s
    dsimp only [F]
    rw [← hs]
  rw [card_aut_cyclicProd π hπ e he, hmin, hsum, hprod]


end AutCard

end H3Aut

namespace H3Final

open H3Hall

variable {F : Type*} [Field F] [Fintype F]

/-- Largest exponent occurring in an exponent vector `e`. -/
private noncomputable def h3LevelMax {k : ℕ} (e : Fin k → ℕ) : ℕ :=
  Finset.univ.sup e

/-- Multiplicity of the part `i+1` in `e`, indexed by `i : Fin (h3LevelMax e)`. -/
private noncomputable def h3LayerMult {k : ℕ} (e : Fin k → ℕ) (i : Fin (h3LevelMax e)) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => e j = (i : ℕ) + 1)).card

/-- Conjugate part `μ'_{i+1} = λ'_{i+2} + w_i` constructed from an increment
sequence `w : Fin L → ℕ`. -/
private noncomputable def muPrimeW {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (h3LevelMax e) → ℕ) (i : Fin (h3LevelMax e)) : ℕ :=
  lambdaPrimeFromLayers (h3LayerMult e) ((i : ℕ) + 2) + w i

/-- Successor `μ'_{i+2}` of the conjugate part above (zero past the top level). -/
private noncomputable def muPrimeWSucc {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (h3LevelMax e) → ℕ) (i : Fin (h3LevelMax e)) : ℕ :=
  if h : (i : ℕ) + 1 < h3LevelMax e then
    muPrimeW e w ⟨(i : ℕ) + 1, h⟩
  else 0

/-- Multiplicity `b_s = μ'_s - μ'_{s+1} = #{parts of μ equal s}`. -/
private noncomputable def bMult {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (h3LevelMax e) → ℕ) (i : Fin (h3LevelMax e)) : ℕ :=
  muPrimeW e w i - muPrimeWSucc e w i

/-- `E = ∑_s (μ'_s)^2 = minSum` of the partition `μ`. -/
private noncomputable def Eexp {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (h3LevelMax e) → ℕ) : ℕ :=
  ∑ i : Fin (h3LevelMax e), (muPrimeW e w i) ^ 2

/-- `∑_s b_s^2` for the multiplicities `b_s` of `μ`. -/
private noncomputable def bsq {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (h3LevelMax e) → ℕ) : ℕ :=
  ∑ i : Fin (h3LevelMax e), (bMult e w i) ^ 2

/-- Product over levels of `|GL_{b_s}(F)|`. -/
private noncomputable def glProduct {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (h3LevelMax e) → ℕ) : ℕ :=
  ∏ i : Fin (h3LevelMax e), ∏ j : Fin (bMult e w i),
    (Nat.card F ^ (bMult e w i) - Nat.card F ^ (j : ℕ))

/-- Automorphism factor `q^(E - ∑ b_s²) ∏ |GL_{b_s}(q)|`. -/
private noncomputable def autFactor {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (h3LevelMax e) → ℕ) : ℕ :=
  Nat.card F ^ (Eexp e w - bsq e w) * glProduct (F := F) e w

/-- Elementary socle dimension `ℓ = ∑_i (m_i - w_i) = k - ∑_i w_i`. -/
private noncomputable def ellW {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (h3LevelMax e) → ℕ) : ℕ :=
  k - ∑ i : Fin (h3LevelMax e), w i

/-- Summand for the increment vector `w`:
`q^(ℓ²) * |Aut(M_μ)| * H_{μ,1^ℓ}^λ * H_{1^ℓ,μ}^λ`. -/
private noncomputable def nwTerm {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (h3LevelMax e) → ℕ) : ℕ :=
  Nat.card F ^ (ellW e w * ellW e w) *
    autFactor (F := F) e w *
    hallQuotientTerm (F := F) (h3LayerMult e) w *
    hallSubmoduleTerm (F := F) (h3LayerMult e)
      (fun i => h3LayerMult e i - w i)

/-- Final `w`-parametrized count for an exponent vector `e`. -/
private noncomputable def Nw {k : ℕ} (e : Fin k → ℕ) : ℕ :=
  ∑ w ∈ Fintype.piFinset (fun i : Fin (h3LevelMax e) =>
      Finset.range (h3LayerMult e i + 1)),
    nwTerm (F := F) e w

end H3Final

namespace H3Final

open H3Hall

variable {F : Type*} [Field F] [Fintype F]

lemma Nw_eq_of_card_eq {K : Type*} [Field K] [Fintype K]
    (hq : Nat.card F = Nat.card K) {k : ℕ} (e : Fin k → ℕ) :
    Nw (F := F) e = Nw (F := K) e := by
  classical
  unfold Nw nwTerm autFactor glProduct Eexp bsq ellW
  simp only [hallQuotientTerm_eq_of_card_eq hq, hallSubmoduleTerm_eq_of_card_eq hq, hq]

end H3Final



namespace H3Class

section ConjugateModuleBridge

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The type sequence of the cyclic product built from `eOfMu` recovers `mu`. -/
theorem typeSeq_eOfMu (π : R) (hπ : Irreducible π) (L : ℕ) (mu : ℕ → ℕ)
    (hdec : ∀ s, 1 ≤ s → mu (s + 1) ≤ mu s)
    (hL : ∀ s, L < s → mu s = 0) (t : ℕ) :
    typeSeq π (CyclicProd π (H3Conj.eOfMu L mu)) t = mu (t + 1) := by
  rw [typeSeq_cyclicProd_eq_conjugatePartition π hπ]
  unfold conjugatePartition
  exact H3Conj.card_filter_eOfMu_eq L mu hdec hL (by omega)

/-- A finite DVR module with type sequence `μ` is linearly isomorphic to the cyclic
product whose exponents are reconstructed by `H3Conj.eOfMu`. -/
theorem nonempty_linearEquiv_eOfMu (π : R) (hπ : Irreducible π) (L : ℕ) (mu : ℕ → ℕ)
    (hdec : ∀ s, 1 ≤ s → mu (s + 1) ≤ mu s)
    (hL : ∀ s, L < s → mu s = 0)
    (N : Type v) [AddCommGroup N] [Module R N] [Finite N]
    (hN : ∀ t, typeSeq π N t = mu (t + 1)) :
    Nonempty (N ≃ₗ[R] CyclicProd π (H3Conj.eOfMu L mu)) := by
  obtain ⟨r', e', _he', ⟨eN⟩⟩ := exists_cyclicProd_equiv_pos (R := R) π hπ N
  have ht : ∀ s, typeSeq π (CyclicProd π (H3Conj.eOfMu L mu)) s =
      typeSeq π (CyclicProd π e') s := by
    intro s
    rw [typeSeq_eOfMu π hπ L mu hdec hL s, ← hN s]
    exact typeSeq_eq_of_linearEquiv π eN s
  obtain ⟨eq⟩ := cyclicProd_equiv_of_typeSeq_eq π hπ (H3Conj.eOfMu L mu) e' ht
  exact ⟨eN.trans eq.symm⟩

end ConjugateModuleBridge

end H3Class

namespace H3Aut

section AutBridge

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The conjugate-sequence coordinate `muPrime` of `eOfMu L mu` equals `mu`. -/
lemma muPrime_eOfMu (L : ℕ) (mu : ℕ → ℕ)
    (hdec : ∀ s, mu (s + 1) ≤ mu s)
    (hL : ∀ s, L < s → mu s = 0) (s : ℕ) (hs : 1 ≤ s) :
    muPrime (H3Conj.eOfMu L mu) s = mu s := by
  unfold muPrime
  exact H3Conj.card_filter_eOfMu_eq L mu (fun t _ => hdec t) hL hs

/-- **Automorphism count bridge.** Any finite `R`-module `N` whose type sequence is
`mu (t + 1)` has the same automorphism-group cardinality as the cyclic product with
exponents reconstructed from `mu`. -/
theorem card_aut_of_typeSeq_mu (π : R) (hπ : Irreducible π)
    [Finite (DVRQuot π 1)] (L : ℕ) (mu : ℕ → ℕ)
    (hdec : ∀ s, mu (s + 1) ≤ mu s)
    (hL : ∀ s, L < s → mu s = 0)
    (N : Type v) [AddCommGroup N] [Module R N] [Finite N]
    (hN : ∀ t : ℕ, H3Class.typeSeq π N t = mu (t + 1)) :
    Nat.card (N ≃ₗ[R] N) =
      (Nat.card (DVRQuot π 1)) ^
          ((∑ s ∈ Finset.Icc 1 L, (mu s) ^ 2) -
            (∑ s ∈ Finset.Icc 1 L, (mu s - mu (s + 1)) ^ 2)) *
        ∏ s ∈ Finset.Icc 1 L,
          ∏ i : Fin (mu s - mu (s + 1)),
            ((Nat.card (DVRQuot π 1)) ^ (mu s - mu (s + 1)) -
              (Nat.card (DVRQuot π 1)) ^ (i : ℕ)) := by
  classical
  let e : Fin (mu 1) → ℕ := H3Conj.eOfMu L mu
  have hdec' : ∀ s, 1 ≤ s → mu (s + 1) ≤ mu s := fun s _ => hdec s
  have he : ∀ i, 1 ≤ e i := fun i => H3Conj.eOfMu_pos L mu hdec' hL i
  have heL : ∀ i, e i ≤ L := fun i => H3Conj.eOfMu_le L mu hdec' hL i
  have hML : levelMax e ≤ L := by
    unfold levelMax
    exact Finset.sup_le fun i _ => heL i
  have hMuPrime : ∀ s, 1 ≤ s → muPrime e s = mu s := by
    intro s hs
    unfold muPrime
    exact H3Conj.card_filter_eOfMu_eq L mu hdec' hL hs
  have hMuZero : ∀ s, levelMax e < s → mu s = 0 := by
    intro s hs
    have hs1 : 1 ≤ s := by omega
    have hmp := hMuPrime s hs1
    have hzero : muPrime e s = 0 := by
      unfold muPrime
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hle := le_levelMax e i
      omega
    rw [← hmp, hzero]
  have hts : ∀ t : ℕ,
      H3Class.typeSeq π N t = H3Class.typeSeq π (H3Class.CyclicProd π e) t := by
    intro t
    rw [hN t, H3Class.typeSeq_cyclicProd π hπ e t]
    exact (H3Conj.card_filter_eOfMu_eq L mu hdec' hL (Nat.succ_pos t)).symm
  haveI hfinC : Finite (H3Class.CyclicProd π e) := finite_cyclicProd π hπ e
  obtain ⟨f⟩ := (H3Class.nonempty_linearEquiv_iff_typeSeq_eq π hπ N
    (H3Class.CyclicProd π e)).mpr hts
  have hcardN : Nat.card (N ≃ₗ[R] N) =
      Nat.card (H3Class.CyclicProd π e ≃ₗ[R] H3Class.CyclicProd π e) := by
    apply Nat.card_congr
    exact
      { toFun := fun A => f.symm.trans (A.trans f)
        invFun := fun B => f.trans (B.trans f.symm)
        left_inv := by
          intro A
          apply LinearEquiv.ext
          intro x
          simp
        right_inv := by
          intro B
          apply LinearEquiv.ext
          intro x
          simp }
  rw [hcardN]
  change Nat.card (CyclicProd π e ≃ₗ[R] CyclicProd π e) = _
  rw [card_aut_cyclicProd_conjugate π hπ e he]
  set q : ℕ := Nat.card (DVRQuot π 1)
  have hsum1 :
      (∑ s ∈ Finset.Icc 1 (levelMax e), (muPrime e s) ^ 2) =
        ∑ s ∈ Finset.Icc 1 L, (mu s) ^ 2 := by
    have hM :
        (∑ s ∈ Finset.Icc 1 (levelMax e), (muPrime e s) ^ 2) =
          ∑ s ∈ Finset.Icc 1 (levelMax e), (mu s) ^ 2 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      rw [hMuPrime s hs1]
    rw [hM]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hML) ?_
    intro s hsL hsM
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hsL).1
    have hMs : levelMax e < s := by
      by_contra h
      exact hsM (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)
    rw [hMuZero s hMs, zero_pow (by norm_num : 2 ≠ 0)]
  have hsum2 :
      (∑ s ∈ Finset.Icc 1 (levelMax e),
          (muPrime e s - muPrime e (s + 1)) ^ 2) =
        ∑ s ∈ Finset.Icc 1 L, (mu s - mu (s + 1)) ^ 2 := by
    have hM :
        (∑ s ∈ Finset.Icc 1 (levelMax e),
            (muPrime e s - muPrime e (s + 1)) ^ 2) =
          ∑ s ∈ Finset.Icc 1 (levelMax e),
            (mu s - mu (s + 1)) ^ 2 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      rw [hMuPrime s hs1, hMuPrime (s + 1) (Nat.succ_pos s)]
    rw [hM]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hML) ?_
    intro s hsL hsM
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hsL).1
    have hMs : levelMax e < s := by
      by_contra h
      exact hsM (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)
    have h0 : mu s = 0 := hMuZero s hMs
    have h0' : mu (s + 1) = 0 := hMuZero (s + 1) (by omega)
    rw [h0, h0']
    norm_num
  have hprod :
      (∏ s ∈ Finset.Icc 1 (levelMax e),
          ∏ i : Fin (muPrime e s - muPrime e (s + 1)),
            (q ^ (muPrime e s - muPrime e (s + 1)) - q ^ (i : ℕ))) =
        ∏ s ∈ Finset.Icc 1 L,
          ∏ i : Fin (mu s - mu (s + 1)),
            (q ^ (mu s - mu (s + 1)) - q ^ (i : ℕ)) := by
    have hM :
        (∏ s ∈ Finset.Icc 1 (levelMax e),
            ∏ i : Fin (muPrime e s - muPrime e (s + 1)),
              (q ^ (muPrime e s - muPrime e (s + 1)) - q ^ (i : ℕ))) =
          ∏ s ∈ Finset.Icc 1 (levelMax e),
            ∏ i : Fin (mu s - mu (s + 1)),
              (q ^ (mu s - mu (s + 1)) - q ^ (i : ℕ)) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      rw [hMuPrime s hs1, hMuPrime (s + 1) (Nat.succ_pos s)]
    rw [hM]
    refine Finset.prod_subset (Finset.Icc_subset_Icc_right hML) ?_
    intro s hsL hsM
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hsL).1
    have hMs : levelMax e < s := by
      by_contra h
      exact hsM (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)
    have h0 : mu s = 0 := hMuZero s hMs
    have h0' : mu (s + 1) = 0 := hMuZero (s + 1) (by omega)
    have hsdiff : mu s - mu (s + 1) = 0 := by omega
    rw [hsdiff]
    simp
  rw [hsum1, hsum2, hprod]

end AutBridge

end H3Aut

namespace H3KFormula

open H3Class

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private noncomputable def powImage (π : R) (s : ℕ) (M : Type v)
    [AddCommGroup M] [Module R M] : Submodule R M :=
  LinearMap.range ((π ^ s) • (LinearMap.id : M →ₗ[R] M))

@[simp]
lemma mem_powImage {π : R} {s : ℕ} {M : Type v} [AddCommGroup M] [Module R M] {x : M} :
    x ∈ powImage π s M ↔ ∃ y : M, π ^ s • y = x := by
  simp [powImage, LinearMap.mem_range]

lemma powImage_pi_iff (π : R) (s : ℕ) {k : ℕ} (e : Fin k → ℕ)
    (x : CyclicProd π e) :
    x ∈ powImage π s (CyclicProd π e) ↔
      ∀ i : Fin k, x i ∈ powImage π s (DVRQuot π (e i)) := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, by
      change π ^ s • y i = ((π ^ s) • y) i
      simp [Pi.smul_apply]⟩
  · intro hx
    choose y hy using hx
    refine ⟨y, ?_⟩
    funext i
    have h := hy i
    simpa [Pi.smul_apply] using h

lemma powImage_bot_of_le_DVRQuot (π : R) {s m : ℕ} (hms : m ≤ s) :
    powImage π s (DVRQuot π m) = ⊥ := by
  ext x
  rw [mem_powImage]
  simp only [Submodule.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩
    have hs : s = (s - m) + m := by omega
    rw [hs, pow_add, mul_smul]
    rw [pow_smul_DVRQuot_eq_zero π m y, smul_zero]
  · intro hx
    rw [hx]
    exact ⟨0, by simp⟩

private noncomputable def socleVec (π : R) {k : ℕ} (e : Fin k → ℕ) (i : Fin k) :
    CyclicProd π e :=
  Pi.single i (if h : 0 < e i then π ^ (e i - 1) • (1 : DVRQuot π (e i)) else 0)

private noncomputable def flagG (π : R) {k : ℕ} (e : Fin k → ℕ) (s : ℕ) :
    Submodule R (CyclicProd π e) :=
  Submodule.span R
    {x : CyclicProd π e | ∃ i : Fin k, s < e i ∧ x = socleVec π e i}

lemma pi_smul_socleVec_eq_zero (π : R) {k : ℕ} {e : Fin k → ℕ} (i : Fin k) :
    π • socleVec π e i = 0 := by
  classical
  unfold socleVec
  ext j
  by_cases hji : j = i
  · subst j
    by_cases hpos : 0 < e i
    · simp only [Pi.single_eq_same, Pi.smul_apply, Pi.zero_apply, dif_pos hpos]
      rw [smul_smul]
      have hpow : π * π ^ (e i - 1) = π ^ (e i) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hpos]
      rw [hpow]
      exact pow_smul_DVRQuot_eq_zero π (e i) _
    · simp [Pi.single_eq_same, hpos]
  · simp [Pi.single_eq_of_ne hji, Pi.smul_apply, hji]

lemma flagG_le_killed_one (π : R) {k : ℕ} {e : Fin k → ℕ} (s : ℕ) :
    flagG π e s ≤ killed π 1 (CyclicProd π e) := by
  classical
  apply Submodule.span_le.mpr
  rintro x ⟨i, hi, rfl⟩
  change socleVec π e i ∈ killed π 1 (CyclicProd π e)
  rw [mem_killed, pow_one]
  exact pi_smul_socleVec_eq_zero π i

lemma socleVec_mem_powImage (π : R) {k : ℕ} {e : Fin k → ℕ} (s : ℕ)
    {i : Fin k} (hi : s < e i) :
    socleVec π e i ∈ powImage π s (CyclicProd π e) := by
  classical
  rw [mem_powImage]
  refine ⟨Pi.single i (if h : 0 < e i then π ^ (e i - 1 - s) • (1 : DVRQuot π (e i)) else 0), ?_⟩
  have hpos : 0 < e i := by omega
  have hsum : s + (e i - 1 - s) = e i - 1 := by omega
  ext j
  by_cases hji : j = i
  · subst j
    simp only [socleVec, Pi.single_eq_same, dif_pos hpos, Pi.smul_apply]
    rw [smul_smul, ← pow_add, hsum]
  · simp [socleVec, Pi.smul_apply, hji]

lemma mem_span_socle_of_mem_killed_one_DVRQuot (π : R) (hπ : Irreducible π)
    {m : ℕ} (hm : 0 < m) {z : DVRQuot π m}
    (hz : z ∈ killed π 1 (DVRQuot π m)) :
    z ∈ Submodule.span R {π ^ (m - 1) • (1 : DVRQuot π m)} := by
  classical
  rw [Submodule.mem_span_singleton]
  rw [mem_killed, pow_one] at hz
  obtain ⟨a, rfl⟩ :=
    Submodule.Quotient.mk_surjective (Ideal.span ({π ^ m} : Set R)) z
  have hmem : π * a ∈ Ideal.span ({π ^ m} : Set R) := by
    have h := hz
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    simpa [smul_eq_mul] using h
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmem
  have hm1 : m = (m - 1) + 1 := by omega
  have ha : a = π ^ (m - 1) * d := by
    apply mul_left_cancel₀ hπ.ne_zero
    calc
      π * a = π ^ m * d := hd
      _ = π ^ ((m - 1) + 1) * d := by rw [← hm1]
      _ = (π ^ (m - 1) * π) * d := by rw [pow_succ]
      _ = π * (π ^ (m - 1) * d) := by ring
  refine ⟨d, ?_⟩
  calc
    d • (π ^ (m - 1) • (1 : DVRQuot π m))
        = (d * π ^ (m - 1)) • (1 : DVRQuot π m) := by rw [smul_smul]
    _ = Submodule.Quotient.mk (d * π ^ (m - 1)) := by
        change (d * π ^ (m - 1)) • (Submodule.Quotient.mk (1 : R) : DVRQuot π m) = _
        rw [← Submodule.Quotient.mk_smul]
        simp
    _ = Submodule.Quotient.mk (π ^ (m - 1) * d) := by rw [mul_comm]
    _ = Submodule.Quotient.mk a := by rw [ha]

lemma flagG_eq_killed_inf_powImage (π : R) (hπ : Irreducible π)
    {k : ℕ} (e : Fin k → ℕ) (s : ℕ) :
    flagG π e s = killed π 1 (CyclicProd π e) ⊓ powImage π s (CyclicProd π e) := by
  classical
  have hpow : flagG π e s ≤ powImage π s (CyclicProd π e) := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    exact socleVec_mem_powImage π s hi
  apply le_antisymm
  · intro x hx
    exact ⟨flagG_le_killed_one π s hx, hpow hx⟩
  · intro x hx
    rcases hx with ⟨hxk, hxpow⟩
    have hxk' : x ∈ killed π 1 (CyclicProd π e) := hxk
    rw [mem_killed, pow_one] at hxk'
    have hxk_coord : ∀ i : Fin k, x i ∈ killed π 1 (DVRQuot π (e i)) := by
      intro i
      rw [mem_killed, pow_one]
      have h := congr_fun hxk' i
      simpa [Pi.smul_apply] using h
    have hxpow_coord : ∀ i : Fin k, x i ∈ powImage π s (DVRQuot π (e i)) :=
      (powImage_pi_iff π s e x).mp hxpow
    have hc_exists : ∀ i : Fin k, ∃ c : R,
        x i = c • (if h : 0 < e i then π ^ (e i - 1) • (1 : DVRQuot π (e i)) else 0) := by
      intro i
      by_cases hs : s < e i
      · have hpos : 0 < e i := by omega
        have hspan := mem_span_socle_of_mem_killed_one_DVRQuot π hπ hpos (hxk_coord i)
        rw [Submodule.mem_span_singleton] at hspan
        obtain ⟨c, hc⟩ := hspan
        refine ⟨c, ?_⟩
        rw [dif_pos hpos]
        exact hc.symm
      · have hle : e i ≤ s := le_of_not_gt hs
        have hbot := powImage_bot_of_le_DVRQuot π hle
        have hxi0 : x i ∈ powImage π s (DVRQuot π (e i)) := hxpow_coord i
        rw [hbot] at hxi0
        have hzero : x i = 0 := by simpa using hxi0
        refine ⟨0, ?_⟩
        simp [hzero]
    let c : Fin k → R := fun i => if hs : s < e i then Classical.choose (hc_exists i) else 0
    have hc : ∀ i : Fin k,
        x i = c i • (if h : 0 < e i then π ^ (e i - 1) • (1 : DVRQuot π (e i)) else 0) := by
      intro i
      by_cases hs : s < e i
      · have hpos : 0 < e i := by omega
        simp only [c, dif_pos hs]
        simpa [dif_pos hpos] using Classical.choose_spec (hc_exists i)
      · have hle : e i ≤ s := le_of_not_gt hs
        have hbot := powImage_bot_of_le_DVRQuot π hle
        have hxi0 : x i ∈ powImage π s (DVRQuot π (e i)) := hxpow_coord i
        rw [hbot] at hxi0
        have hzero : x i = 0 := by simpa using hxi0
        simp only [c, dif_neg hs, zero_smul]
        exact hzero
    have hterm_mem : ∀ i : Fin k, c i • socleVec π e i ∈ flagG π e s := by
      intro i
      by_cases hs : s < e i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hs, rfl⟩)
      · have hci : c i = 0 := by
          change (if h : s < e i then Classical.choose (hc_exists i) else 0) = 0
          rw [dif_neg hs]
        rw [hci, zero_smul]
        exact Submodule.zero_mem _
    have hxsum : x = ∑ i : Fin k, c i • socleVec π e i := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · calc
          x j = c j • (if h : 0 < e j then
              π ^ (e j - 1) • (1 : DVRQuot π (e j)) else 0) := hc j
          _ = c j • (socleVec π e j j) := by rw [socleVec, Pi.single_eq_same]
          _ = (c j • socleVec π e j) j := by rw [Pi.smul_apply]
      · intro b _ hbj
        simp [Pi.smul_apply, socleVec, Pi.single_eq_of_ne (Ne.symm hbj)]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hxsum]
    exact Submodule.sum_mem _ (fun i _ => hterm_mem i)

lemma mkQ_eq_zero_iff {M : Type v} [AddCommGroup M] [Module R M]
    (K : Submodule R M) (x : M) : K.mkQ x = 0 ↔ x ∈ K := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

lemma length_killed_quotient_add_length_submodule
    (π : R) (hπ : Irreducible π)
    {k : ℕ} (e : Fin k → ℕ)
    (K : Submodule R (CyclicProd π e))
    (hK : K ≤ killed π 1 (CyclicProd π e))
    (s : ℕ) :
    Module.length R (killed π s ((CyclicProd π e) ⧸ K)) + Module.length R K =
      Module.length R (killed π s (CyclicProd π e)) +
        Module.length R ↥(K ⊓ flagG π e s) := by
  classical
  let M : Type u := CyclicProd π e
  let q : Type u := M ⧸ K
  let S : Submodule R M := Submodule.comap K.mkQ (killed π s q)
  have hmemS : ∀ x : M, x ∈ S ↔ π ^ s • x ∈ K := by
    intro x
    change K.mkQ x ∈ killed π s q ↔ π ^ s • x ∈ K
    rw [mem_killed, ← LinearMap.map_smul K.mkQ (π ^ s) x, mkQ_eq_zero_iff]
  have hKS : K ≤ S := by
    intro x hx
    rw [hmemS]
    exact K.smul_mem (π ^ s) hx
  let f1 : K →ₗ[R] S := Submodule.inclusion hKS
  let g1 : S →ₗ[R] killed π s q :=
    { toFun := fun x => ⟨K.mkQ x.1, by exact x.2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro r x
        apply Subtype.ext
        simp }
  have hf1 : Function.Injective f1 := Submodule.inclusion_injective hKS
  have hg1 : Function.Surjective g1 := by
    intro y
    obtain ⟨x, hx⟩ := K.mkQ_surjective y.1
    refine ⟨⟨x, ?_⟩, ?_⟩
    · change K.mkQ x ∈ killed π s q
      rw [hx]
      exact y.2
    · apply Subtype.ext
      exact hx
  have hexact1 : Function.Exact f1 g1 := by
    intro y
    constructor
    · intro hy
      have hyK : y.1 ∈ K := by
        have hval : K.mkQ y.1 = 0 := by
          have h := congr_arg Subtype.val hy
          dsimp [g1] at h
          exact h
        exact (mkQ_eq_zero_iff K y.1).mp hval
      refine ⟨⟨y.1, hyK⟩, ?_⟩
      apply Subtype.ext
      rfl
    · rintro ⟨x, rfl⟩
      apply Subtype.ext
      exact (mkQ_eq_zero_iff K x.1).mpr x.2
  have hlen1 : Module.length R S =
      Module.length R K + Module.length R (killed π s q) :=
    Module.length_eq_add_of_exact f1 g1 hf1 hg1 hexact1
  have hkilled_le_S : killed π s M ≤ S := by
    intro x hx
    rw [hmemS]
    have hx0 : π ^ s • x = 0 := (mem_killed.mp hx)
    rw [hx0]
    exact K.zero_mem
  let f2 : killed π s M →ₗ[R] S := Submodule.inclusion hkilled_le_S
  let g2 : S →ₗ[R] ↥(K ⊓ powImage π s M) :=
    { toFun := fun x => ⟨π ^ s • x.1, by
        rw [Submodule.mem_inf]
        exact ⟨(hmemS x.1).mp x.2, mem_powImage.mpr ⟨x.1, rfl⟩⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp [smul_add]
      map_smul' := by
        intro r x
        apply Subtype.ext
        simp [smul_smul, mul_comm] }
  have hf2 : Function.Injective f2 := Submodule.inclusion_injective hkilled_le_S
  have hg2 : Function.Surjective g2 := by
    intro y
    have hy := Submodule.mem_inf.mp y.2
    have hyPow : y.1 ∈ powImage π s M := hy.2
    rw [mem_powImage] at hyPow
    obtain ⟨x, hx⟩ := hyPow
    have hxK : π ^ s • x ∈ K := by
      rw [hx]
      exact hy.1
    refine ⟨⟨x, (hmemS x).mpr hxK⟩, ?_⟩
    apply Subtype.ext
    exact hx
  have hexact2 : Function.Exact f2 g2 := by
    intro y
    constructor
    · intro hy
      have hy0 : π ^ s • y.1 = 0 := by
        have h : (g2 y).1 = (0 : ↥(K ⊓ powImage π s M)).1 :=
          congr_arg Subtype.val hy
        simpa [g2] using h
      have hyk : y.1 ∈ killed π s M := mem_killed.mpr hy0
      refine ⟨⟨y.1, hyk⟩, ?_⟩
      apply Subtype.ext
      rfl
    · rintro ⟨x, rfl⟩
      have hx0 : π ^ s • x.1 = 0 := mem_killed.mp x.2
      apply Subtype.ext
      simpa [g2, f2] using hx0
  have hlen2 : Module.length R S =
      Module.length R (killed π s M) +
        Module.length R ↥(K ⊓ powImage π s M) :=
    Module.length_eq_add_of_exact f2 g2 hf2 hg2 hexact2
  have hcomb : Module.length R (killed π s q) + Module.length R K =
      Module.length R (killed π s M) + Module.length R ↥(K ⊓ powImage π s M) := by
    rw [add_comm (Module.length R (killed π s q)), ← hlen1, hlen2]
  have hKinf : K ⊓ powImage π s M = K ⊓ flagG π e s := by
    rw [flagG_eq_killed_inf_powImage π hπ e s]
    rw [← inf_assoc, inf_eq_left.mpr hK]
  calc
    Module.length R (killed π s ((CyclicProd π e) ⧸ K)) + Module.length R K
        = Module.length R (killed π s q) + Module.length R K := by rfl
    _ = Module.length R (killed π s M) + Module.length R ↥(K ⊓ powImage π s M) := hcomb
    _ = Module.length R (killed π s M) + Module.length R ↥(K ⊓ flagG π e s) := by
        rw [hKinf]
    _ = Module.length R (killed π s (CyclicProd π e)) +
          Module.length R ↥(K ⊓ flagG π e s) := by rfl

private noncomputable def flagDim (π : R) {k : ℕ} (e : Fin k → ℕ)
    (K : Submodule R (CyclicProd π e)) (s : ℕ) : ℕ :=
  (Module.length R ↥(K ⊓ flagG π e s)).toNat

lemma length_CyclicProd_ne_top (π : R) (hπ : Irreducible π)
    {k : ℕ} (e : Fin k → ℕ) :
    Module.length R (CyclicProd π e) ≠ ⊤ := by
  rw [length_CyclicProd π hπ e]
  exact ENat.sum_ne_top.mpr (fun i _ => ENat.natCast_ne_top (e i))

lemma length_submodule_ne_top {M : Type v} [AddCommGroup M] [Module R M]
    (hM : Module.length R M ≠ ⊤) (N : Submodule R M) :
    Module.length R ↥N ≠ ⊤ :=
  ne_top_of_le_ne_top hM
    (Module.length_le_of_injective N.subtype N.subtype_injective)

lemma killed_mono (π : R) {M : Type v} [AddCommGroup M] [Module R M]
    {s r : ℕ} (hsr : s ≤ r) : killed π s M ≤ killed π r M := by
  intro x hx
  rw [mem_killed] at hx ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hsr
  rw [pow_add, mul_smul, hx, smul_zero]

lemma flagG_anti (π : R) {k : ℕ} (e : Fin k → ℕ) {s r : ℕ} (hsr : s ≤ r) :
    flagG π e r ≤ flagG π e s := by
  apply Submodule.span_mono
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, by omega, rfl⟩

theorem typeSeq_quotient_eq_card_add_flagDim_sub
    (π : R) (hπ : Irreducible π)
    {k : ℕ} (e : Fin k → ℕ)
    (K : Submodule R (CyclicProd π e))
    (hK : K ≤ killed π 1 (CyclicProd π e))
    {t : ℕ} (ht1 : 1 ≤ t) (htL : t ≤ Finset.univ.sup e) :
    typeSeq π ((CyclicProd π e) ⧸ K) (t - 1) =
      (Finset.univ.filter (fun i : Fin k => t ≤ e i)).card +
        flagDim π e K t - flagDim π e K (t - 1) := by
  have ht : t - 1 + 1 = t := Nat.sub_add_cancel ht1
  have hMfinite : Module.length R (CyclicProd π e) ≠ ⊤ :=
    length_CyclicProd_ne_top π hπ e
  have hKfinite : Module.length R K ≠ ⊤ :=
    length_submodule_ne_top hMfinite K
  have hqfinite : Module.length R ((CyclicProd π e) ⧸ K) ≠ ⊤ :=
    ne_top_of_le_ne_top hMfinite
      (Module.length_le_of_surjective K.mkQ K.mkQ_surjective)
  have hlfinite (s : ℕ) :
      Module.length R (killed π s ((CyclicProd π e) ⧸ K)) ≠ ⊤ :=
    length_submodule_ne_top hqfinite _
  have hmfinite (s : ℕ) :
      Module.length R (killed π s (CyclicProd π e)) ≠ ⊤ :=
    length_submodule_ne_top hMfinite _
  have hnat (s : ℕ) :
      (Module.length R (killed π s ((CyclicProd π e) ⧸ K))).toNat +
          (Module.length R K).toNat =
        (Module.length R (killed π s (CyclicProd π e))).toNat +
          flagDim π e K s := by
    have hlen := length_killed_quotient_add_length_submodule π hπ e K hK s
    have hfin_inf :
        Module.length R ↥(K ⊓ flagG π e s) ≠ ⊤ :=
      length_submodule_ne_top hMfinite _
    have hlen' :
        Module.length R (killed π s ((CyclicProd π e) ⧸ K)) +
            Module.length R K =
          Module.length R (killed π s (CyclicProd π e)) +
            (flagDim π e K s : ℕ∞) := by
      simpa [flagDim, ENat.natCast_toNat hfin_inf] using hlen
    have htoNat := congr_arg ENat.toNat hlen'
    rw [ENat.toNat_add (hlfinite s) hKfinite,
      ENat.toNat_add (hmfinite s) (ENat.natCast_ne_top _),
      ENat.toNat_natCast] at htoNat
    exact htoNat
  -- the cardinality term is the typeSeq of the cyclic product
  have hcard :
      (Module.length R (killed π t (CyclicProd π e))).toNat -
          (Module.length R (killed π (t - 1) (CyclicProd π e))).toNat =
        (Finset.univ.filter (fun i : Fin k => t ≤ e i)).card := by
    have h := typeSeq_cyclicProd π hπ e (t - 1)
    rw [typeSeq] at h
    rw [ht] at h
    exact h
  -- monotonicities of the killed lengths
  have hq_le : killed π (t - 1) ((CyclicProd π e) ⧸ K) ≤
      killed π t ((CyclicProd π e) ⧸ K) := by
    rw [← ht]
    exact killed_mono π (Nat.le_succ _)
  have hLmono :
      (Module.length R (killed π (t - 1) ((CyclicProd π e) ⧸ K))).toNat ≤
        (Module.length R (killed π t ((CyclicProd π e) ⧸ K))).toNat :=
    ENat.toNat_le_toNat
      (Module.length_le_of_injective (Submodule.inclusion hq_le)
        (Submodule.inclusion_injective hq_le))
      (hlfinite t)
  have hM_le : killed π (t - 1) (CyclicProd π e) ≤
      killed π t (CyclicProd π e) := by
    rw [← ht]
    exact killed_mono π (Nat.le_succ _)
  have hMmono :
      (Module.length R (killed π (t - 1) (CyclicProd π e))).toNat ≤
        (Module.length R (killed π t (CyclicProd π e))).toNat :=
    ENat.toNat_le_toNat
      (Module.length_le_of_injective (Submodule.inclusion hM_le)
        (Submodule.inclusion_injective hM_le))
      (hmfinite t)
  have hflag_le : flagG π e t ≤ flagG π e (t - 1) := by
    rw [← ht]
    exact flagG_anti π e (Nat.le_succ _)
  have hKflag_le : K ⊓ flagG π e t ≤ K ⊓ flagG π e (t - 1) :=
    inf_le_inf_left K hflag_le
  have hDmono :
      flagDim π e K t ≤ flagDim π e K (t - 1) := by
    unfold flagDim
    exact ENat.toNat_le_toNat
      (Module.length_le_of_injective (Submodule.inclusion hKflag_le)
        (Submodule.inclusion_injective hKflag_le))
      (length_submodule_ne_top hMfinite _)
  have h1 := hnat t
  have h2 := hnat (t - 1)
  unfold typeSeq
  rw [ht]
  omega

lemma flagDim_zero (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (K : Submodule R (CyclicProd π e))
    (hK : K ≤ killed π 1 (CyclicProd π e)) :
    flagDim π e K 0 = (Module.length R K).toNat := by
  unfold flagDim
  have htop : powImage π 0 (CyclicProd π e) = ⊤ := by
    ext x
    rw [mem_powImage]
    simp
  have hG : flagG π e 0 = killed π 1 (CyclicProd π e) := by
    rw [flagG_eq_killed_inf_powImage π hπ e 0, htop, inf_top_eq]
  rw [hG, inf_eq_left.mpr hK]

lemma flagDim_sup_eq_zero (π : R) {k : ℕ} (e : Fin k → ℕ)
    (K : Submodule R (CyclicProd π e)) :
    flagDim π e K (Finset.univ.sup e) = 0 := by
  unfold flagDim
  have hG : flagG π e (Finset.univ.sup e) = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    have hle : e i ≤ Finset.univ.sup e := Finset.le_sup (Finset.mem_univ i)
    omega
  rw [hG, inf_bot_eq]
  simp [Module.length_bot]

end H3KFormula


namespace H3IFormula

open scoped BigOperators
open Submodule

section Setup

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The residue-field scalar action as a linear map `R →ₗ[R] F`. -/
private noncomputable def residueLinear : R →ₗ[R] IsLocalRing.ResidueField R where
  toFun := IsLocalRing.residue R
  map_add' := fun a b => map_add (IsLocalRing.residue R) a b
  map_smul' := by
    intro r a
    change IsLocalRing.residue R (r * a) = r • IsLocalRing.residue R a
    rw [map_mul]
    rfl

lemma residue_smul_eq_smul (c : R) (r : IsLocalRing.ResidueField R)
    (v : IsLocalRing.ResidueField R) (h : IsLocalRing.residue R c = r) :
    c • v = r • v := by
  rw [Algebra.smul_def]
  change IsLocalRing.residue R c * v = r • v
  rw [h]
  rfl

lemma residue_smul_eq_zero {c : R} (v : IsLocalRing.ResidueField R)
    (h : IsLocalRing.residue R c = 0) : c • v = 0 := by
  rw [Algebra.smul_def]
  change IsLocalRing.residue R c * v = 0
  rw [h, zero_mul]

lemma irreducible_mem_maximalIdeal {π : R} (hπ : Irreducible π) :
    π ∈ IsLocalRing.maximalIdeal R := by
  rw [hπ.maximalIdeal_eq]
  exact Ideal.mem_span_singleton_self π

lemma irreducible_residue_eq_zero {π : R} (hπ : Irreducible π) :
    IsLocalRing.residue R π = 0 :=
  (IsLocalRing.residue_eq_zero_iff π).mpr (irreducible_mem_maximalIdeal hπ)

/-- Reduction map from a cyclic quotient to the residue field. -/
private noncomputable def redFactor (π : R) (hπ : Irreducible π) {a : ℕ} (ha : 1 ≤ a) :
    H3Class.DVRQuot π a →ₗ[R] IsLocalRing.ResidueField R :=
  (Ideal.span ({π ^ a} : Set R)).liftQ (residueLinear (R := R)) (by
    intro x hx
    rw [LinearMap.mem_ker]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    change IsLocalRing.residue R (c * π ^ a) = 0
    rw [map_mul]
    have hpow : π ^ a ∈ IsLocalRing.maximalIdeal R :=
      Ideal.pow_mem_of_mem _ (irreducible_mem_maximalIdeal hπ) a (by omega)
    have hres : IsLocalRing.residue R (π ^ a) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hpow
    rw [hres, mul_zero])

lemma redFactor_mk (π : R) (hπ : Irreducible π) {a : ℕ} (ha : 1 ≤ a) (r : R) :
    redFactor π hπ ha (Submodule.Quotient.mk r : H3Class.DVRQuot π a) =
      IsLocalRing.residue R r := rfl

lemma redFactor_surjective (π : R) (hπ : Irreducible π) {a : ℕ} (ha : 1 ≤ a) :
    Function.Surjective (redFactor π hπ ha) := by
  intro c
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective c
  refine ⟨Submodule.Quotient.mk r, ?_⟩
  rw [redFactor_mk, hr]

lemma redFactor_eq_zero_iff (π : R) (hπ : Irreducible π) {a : ℕ} (ha : 1 ≤ a)
    (z : H3Class.DVRQuot π a) :
    redFactor π hπ ha z = 0 ↔ ∃ y : H3Class.DVRQuot π a, π • y = z := by
  constructor
  · obtain ⟨r, rfl⟩ :=
      Submodule.Quotient.mk_surjective (Ideal.span ({π ^ a} : Set R)) z
    intro h
    have hres : IsLocalRing.residue R r = 0 := by
      rw [← redFactor_mk π hπ ha r]
      exact h
    have hr : r ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.residue_eq_zero_iff r).mp hres
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hr
    obtain ⟨c, hc⟩ := hr
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    rw [← Submodule.Quotient.mk_smul]
    change (Submodule.Quotient.mk (π * c) : H3Class.DVRQuot π a) =
      Submodule.Quotient.mk r
    rw [mul_comm, hc]
  · rintro ⟨y, rfl⟩
    rw [map_smul]
    exact residue_smul_eq_zero _ (irreducible_residue_eq_zero hπ)

lemma redFactor_eq_zero_of_killed (π : R) (hπ : Irreducible π) {t a : ℕ}
    (ha : 1 ≤ a) (hta : t < a) (z : H3Class.DVRQuot π a)
    (hz : π ^ t • z = 0) : redFactor π hπ ha z = 0 := by
  obtain ⟨r, rfl⟩ :=
    Submodule.Quotient.mk_surjective (Ideal.span ({π ^ a} : Set R)) z
  have hres : IsLocalRing.residue R r = 0 := by
    by_contra hr0
    have hmem : IsLocalRing.residue R r ≠ 0 := hr0
    -- from killed condition derive r ∈ maximalIdeal
    have hmk : (Submodule.Quotient.mk (π ^ t * r) : H3Class.DVRQuot π a) = 0 := by
      have hz' : (π ^ t) • (Submodule.Quotient.mk r : H3Class.DVRQuot π a) = 0 := hz
      rw [← Submodule.Quotient.mk_smul] at hz'
      simpa [smul_eq_mul] using hz'
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton'] at hmk
    obtain ⟨c, hc⟩ := hmk
    -- c * π^a = π^t * r
    have hc' : c * π ^ a = π ^ t * r := hc
    have hpow : π ^ a = π ^ t * π ^ (a - t) := by
      rw [← pow_add, Nat.add_sub_cancel' hta.le]
    rw [hpow] at hc'
    have hcancel : π ^ t * (c * π ^ (a - t)) = π ^ t * r := by
      calc
        π ^ t * (c * π ^ (a - t)) = c * (π ^ t * π ^ (a - t)) := by ring
        _ = π ^ t * r := hc'
    have hcr : c * π ^ (a - t) = r :=
      mul_left_cancel₀ (H3Class.pow_ne_zero_of_irreducible hπ t) hcancel
    have hdpos : 1 ≤ a - t := by omega
    have hr_span : r ∈ Ideal.span ({π} : Set R) := by
      rw [Ideal.mem_span_singleton']
      refine ⟨c * π ^ (a - t - 1), ?_⟩
      rw [← hcr]
      have hdecomp : π ^ (a - t) = π * π ^ (a - t - 1) := by
        calc
          π ^ (a - t) = π ^ ((a - t - 1) + 1) := by
            rw [Nat.sub_add_cancel hdpos]
          _ = π * π ^ (a - t - 1) := by rw [pow_succ']
      rw [hdecomp]
      ring
    have hr_max : r ∈ IsLocalRing.maximalIdeal R := by
      rw [hπ.maximalIdeal_eq]
      exact hr_span
    exact hr0 ((IsLocalRing.residue_eq_zero_iff r).mpr hr_max)
  rw [redFactor_mk, hres]

/-- The `π`-multiple submodule `π M` of a cyclic product. -/
private noncomputable def piM (π : R) {k : ℕ} (e : Fin k → ℕ) :
    Submodule R (H3Class.CyclicProd π e) :=
  LinearMap.range (LinearMap.lsmul R (H3Class.CyclicProd π e) π)

lemma mem_piM_iff (π : R) {k : ℕ} (e : Fin k → ℕ) (x : H3Class.CyclicProd π e) :
    x ∈ piM π e ↔ ∀ i, ∃ y : H3Class.DVRQuot π (e i), π • y = x i := by
  rw [piM, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, rfl⟩
  · intro h
    choose y hy using h
    refine ⟨y, ?_⟩
    funext i
    exact hy i

/-- Coordinatewise reduction `M → F^k`. -/
private noncomputable def redMap (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) :
    H3Class.CyclicProd π e →ₗ[R] (Fin k → IsLocalRing.ResidueField R) :=
  LinearMap.pi fun i => (redFactor π hπ (he i)).comp (LinearMap.proj i)

lemma redMap_apply (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (x : H3Class.CyclicProd π e) (i : Fin k) :
    redMap π hπ e he x i = redFactor π hπ (he i) (x i) := rfl

lemma redMap_surjective (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) :
    Function.Surjective (redMap π hπ e he) := by
  intro v
  choose x hx using fun i => redFactor_surjective π hπ (he i) (v i)
  refine ⟨x, ?_⟩
  funext i
  simpa [redMap_apply] using hx i

lemma redMap_ker (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) :
    LinearMap.ker (redMap π hπ e he) = piM π e := by
  ext x
  rw [LinearMap.mem_ker, mem_piM_iff]
  constructor
  · intro hx i
    apply (redFactor_eq_zero_iff π hπ (he i) (x i)).mp
    have := congr_fun hx i
    simpa [redMap_apply] using this
  · intro h
    funext i
    have hi := (redFactor_eq_zero_iff π hπ (he i) (x i)).mpr (h i)
    simpa [redMap_apply] using hi

/-- The flag subspace `F_s`: coordinates with `e i ≤ s` are free. -/
private noncomputable def levelSub (R : Type u) [CommRing R] [IsLocalRing R] {k : ℕ}
    (e : Fin k → ℕ) (s : ℕ) :
    Submodule (IsLocalRing.ResidueField R) (Fin k → IsLocalRing.ResidueField R) where
  carrier := {v | ∀ i, s < e i → v i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

lemma mem_levelSub {k : ℕ} {e : Fin k → ℕ} {s : ℕ}
    {v : Fin k → IsLocalRing.ResidueField R} :
    v ∈ levelSub (R := R) e s ↔ ∀ i, s < e i → v i = 0 := Iff.rfl

lemma levelSub_zero {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i) :
    levelSub R e 0 = ⊥ := by
  ext v
  rw [mem_levelSub]
  constructor
  · intro hv
    ext i
    exact hv i (by have := he i; omega)
  · intro hv i hi
    have : v = 0 := by simpa using hv
    rw [this]
    rfl

lemma levelSub_mono {k : ℕ} {e : Fin k → ℕ} {s t : ℕ} (hst : s ≤ t) :
    levelSub R e s ≤ levelSub R e t := by
  intro v hv i hi
  exact hv i (by omega)

end Setup

section SubmoduleFlag

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma residue_smul_eq_smul_pi {ι : Type*} (c : R) (r : IsLocalRing.ResidueField R)
    (v : ι → IsLocalRing.ResidueField R)
    (h : IsLocalRing.residue R c = r) : c • v = r • v := by
  funext i
  exact residue_smul_eq_smul c r (v i) h

/-- The image of a submodule `I ≤ M` in `V = M / πM ≅ F^k`, viewed as an
`F`-subspace. -/
private noncomputable def Wsub (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (I : Submodule R (H3Class.CyclicProd π e)) :
    Submodule (IsLocalRing.ResidueField R) (Fin k → IsLocalRing.ResidueField R) where
  carrier := {v | ∃ x ∈ I, redMap π hπ e he x = v}
  zero_mem' := by
    refine ⟨0, I.zero_mem, ?_⟩
    simp
  add_mem' := by
    rintro v w ⟨x, hxI, rfl⟩ ⟨y, hyI, rfl⟩
    refine ⟨x + y, I.add_mem hxI hyI, ?_⟩
    simp
  smul_mem' := by
    rintro c v ⟨x, hxI, rfl⟩
    obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective c
    refine ⟨r • x, I.smul_mem r hxI, ?_⟩
    calc
      redMap π hπ e he (r • x) = r • redMap π hπ e he x := map_smul _ r x
      _ = c • redMap π hπ e he x :=
        residue_smul_eq_smul_pi r c (redMap π hπ e he x) hr

lemma mem_Wsub (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (I : Submodule R (H3Class.CyclicProd π e))
    {v : Fin k → IsLocalRing.ResidueField R} :
    v ∈ Wsub π hπ e he I ↔ ∃ x ∈ I, redMap π hπ e he x = v := Iff.rfl

/-- `r_s = dim_F(W ∩ F_s)`. -/
private noncomputable def rVal (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (I : Submodule R (H3Class.CyclicProd π e)) (s : ℕ) : ℕ :=
  Module.finrank (IsLocalRing.ResidueField R)
    ↥(Wsub π hπ e he I ⊓ levelSub R e s)

lemma rVal_zero (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (I : Submodule R (H3Class.CyclicProd π e)) :
    rVal π hπ e he I 0 = 0 := by
  unfold rVal
  rw [levelSub_zero (R := R) e he]
  simp

/-- Linear equivalence between `F_s` and functions on the coordinates with
`e i ≤ s`. -/
private noncomputable def levelSubEquiv (R : Type u) [CommRing R] [IsLocalRing R]
    {k : ℕ} (e : Fin k → ℕ) (s : ℕ) :
    ↥(levelSub R e s) ≃ₗ[IsLocalRing.ResidueField R]
      ({i : Fin k // e i ≤ s} → IsLocalRing.ResidueField R) := by
  classical
  let F := IsLocalRing.ResidueField R
  let toFun : ↥(levelSub R e s) →ₗ[F] ({i : Fin k // e i ≤ s} → F) :=
    { toFun := fun v i => v.1 i.1
      map_add' := by intro v w; funext i; rfl
      map_smul' := by intro c v; funext i; rfl }
  refine LinearEquiv.ofBijective toFun ⟨?_, ?_⟩
  · intro v w h
    apply Subtype.ext
    funext i
    by_cases hi : e i ≤ s
    · exact congr_fun h ⟨i, hi⟩
    · have hsi : s < e i := not_le.mp hi
      have hv : v.1 i = 0 := v.2 i hsi
      have hw : w.1 i = 0 := w.2 i hsi
      rw [hv, hw]
  · intro g
    let v : Fin k → F := fun i => if h : e i ≤ s then g ⟨i, h⟩ else 0
    have hv : v ∈ levelSub R e s := by
      intro i hi
      have hnot : ¬ e i ≤ s := by omega
      simp [v, hnot]
    refine ⟨⟨v, hv⟩, ?_⟩
    funext i
    change v i.1 = g i
    simp [v, i.2]

lemma finrank_levelSub (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (s : ℕ) :
    Module.finrank (IsLocalRing.ResidueField R) ↥(levelSub R e s) =
      (Finset.univ.filter (fun i : Fin k => e i ≤ s)).card := by
  rw [LinearEquiv.finrank_eq (levelSubEquiv R e s)]
  rw [Module.finrank_fintype_fun_eq_card]
  rw [Fintype.card_subtype]

/-- The image in `V` of the `π^t`-torsion of `M` is exactly the flag `F_t`. -/
lemma red_image_killed_eq_levelSub (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i) (t : ℕ) :
    Wsub π hπ e he (H3Class.killed π t (H3Class.CyclicProd π e)) =
      levelSub R e t := by
  classical
  ext v
  constructor
  · intro hv
    rw [mem_Wsub] at hv
    obtain ⟨x, hxK, rfl⟩ := hv
    rw [mem_levelSub]
    intro i hit
    have hxkill : π ^ t • x = 0 := (H3Class.mem_killed).mp hxK
    have hcoord : π ^ t • x i = 0 := by
      have := congr_fun hxkill i
      simpa [Pi.smul_apply] using this
    have hredzero :=
      redFactor_eq_zero_of_killed π hπ (he i) hit (x i) hcoord
    simpa [redMap_apply] using hredzero
  · intro hv
    rw [mem_levelSub] at hv
    have hcoord : ∀ i : Fin k, ∃ z : H3Class.DVRQuot π (e i),
        π ^ t • z = 0 ∧ redFactor π hπ (he i) z = v i := by
      intro i
      by_cases hit : t < e i
      · have hvi : v i = 0 := hv i hit
        refine ⟨0, ?_, ?_⟩
        · simp
        · simp [hvi]
      · have hle : e i ≤ t := le_of_not_gt hit
        obtain ⟨z, hz⟩ := redFactor_surjective π hπ (he i) (v i)
        refine ⟨z, ?_, hz⟩
        have htpow : π ^ t = π ^ (t - e i) * π ^ e i := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [htpow, mul_smul, H3Class.pow_smul_DVRQuot_eq_zero π (e i) z, smul_zero]
    choose x hx using hcoord
    rw [mem_Wsub]
    refine ⟨x, ?_, ?_⟩
    · rw [H3Class.mem_killed]
      funext i
      simp only [Pi.smul_apply, Pi.zero_apply]
      exact (hx i).1
    · funext i
      rw [redMap_apply]
      exact (hx i).2

lemma Wsub_sup_killed_eq (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (I : Submodule R (H3Class.CyclicProd π e)) (t : ℕ) :
    Wsub π hπ e he (I ⊔ H3Class.killed π t (H3Class.CyclicProd π e)) =
      Wsub π hπ e he I ⊔ levelSub R e t := by
  ext v
  constructor
  · intro hv
    rw [mem_Wsub] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rw [Submodule.mem_sup] at hx
    obtain ⟨i, hiI, q, hqK, hsum⟩ := hx
    have hredsum : redMap π hπ e he x =
        redMap π hπ e he i + redMap π hπ e he q := by
      rw [← hsum, map_add]
    rw [hredsum]
    exact Submodule.add_mem_sup
      ((mem_Wsub π hπ e he I).mpr ⟨i, hiI, rfl⟩)
      (by
        rw [← red_image_killed_eq_levelSub π hπ e he t]
        exact (mem_Wsub π hπ e he (H3Class.killed π t (H3Class.CyclicProd π e))).mpr
          ⟨q, hqK, rfl⟩)
  · intro hv
    rw [Submodule.mem_sup] at hv
    obtain ⟨w, hw, f, hf, hsum⟩ := hv
    rw [mem_Wsub] at hw
    obtain ⟨x, hxI, rfl⟩ := hw
    have hf' : f ∈ Wsub π hπ e he (H3Class.killed π t (H3Class.CyclicProd π e)) := by
      rw [red_image_killed_eq_levelSub]; exact hf
    rw [mem_Wsub] at hf'
    obtain ⟨q, hqK, rfl⟩ := hf'
    rw [mem_Wsub]
    refine ⟨x + q, Submodule.add_mem_sup hxI hqK, ?_⟩
    rw [map_add, hsum]

end SubmoduleFlag

section LengthArith

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Natural-number valued module length (finite modules only in our applications). -/
private noncomputable def lenR (X : Type v) [AddCommGroup X] [Module R X] : ℕ :=
  (Module.length R X).toNat

lemma lenR_eq_of_equiv {X : Type v} {Y : Type w} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) : lenR (R := R) X = lenR (R := R) Y := by
  unfold lenR
  rw [e.length_eq]

lemma lenR_eq_add_of_exact {N : Type v} {M : Type w} {P : Type z}
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] M) (g : M →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (H : Function.Exact (f : N → M) g)
    (hN : Module.length R N ≠ ⊤) (hP : Module.length R P ≠ ⊤) :
    lenR (R := R) M = lenR (R := R) N + lenR (R := R) P := by
  unfold lenR
  rw [Module.length_eq_add_of_exact f g hf hg H, ENat.toNat_add hN hP]

lemma lenR_eq_add_quotient {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M)
    (hN : Module.length R ↥N ≠ ⊤)
    (hQ : Module.length R (M ⧸ N) ≠ ⊤) :
    lenR (R := R) M = lenR (R := R) ↥N + lenR (R := R) (M ⧸ N) :=
  lenR_eq_add_of_exact N.subtype N.mkQ N.subtype_injective
    (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N) hN hQ

lemma length_ne_top_of_injective {X : Type v} {Y : Type w}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : X →ₗ[R] Y) (hf : Function.Injective f)
    (hY : Module.length R Y ≠ ⊤) : Module.length R X ≠ ⊤ := by
  have hle := Module.length_le_of_injective f hf
  intro hX
  rw [hX] at hle
  exact hY (top_le_iff.mp hle)

lemma length_ne_top_of_surjective {X : Type v} {Y : Type w}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (g : X →ₗ[R] Y) (hg : Function.Surjective g)
    (hX : Module.length R X ≠ ⊤) : Module.length R Y ≠ ⊤ := by
  have hle := Module.length_le_of_surjective g hg
  intro hY
  rw [hY] at hle
  exact hX (top_le_iff.mp hle)

lemma length_submodule_ne_top {M : Type v} [AddCommGroup M] [Module R M]
    (hM : Module.length R M ≠ ⊤) (N : Submodule R M) :
    Module.length R ↥N ≠ ⊤ :=
  length_ne_top_of_injective N.subtype N.subtype_injective hM

lemma length_quotient_ne_top {M : Type v} [AddCommGroup M] [Module R M]
    (hM : Module.length R M ≠ ⊤) (N : Submodule R M) :
    Module.length R (M ⧸ N) ≠ ⊤ :=
  length_ne_top_of_surjective N.mkQ (Submodule.mkQ_surjective N) hM

lemma length_cyclicProd_ne_top (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ) :
    Module.length R (H3Class.CyclicProd π e) ≠ ⊤ := by
  rw [H3Class.length_CyclicProd π hπ e]
  have hcast : (∑ i, (e i : ℕ∞)) = ((∑ i, e i : ℕ) : ℕ∞) := by
    simp [Nat.cast_sum]
  rw [hcast]
  simp

lemma lenR_cyclicProd (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ) :
    lenR (R := R) (H3Class.CyclicProd π e) = ∑ i, e i := by
  unfold lenR
  rw [H3Class.length_CyclicProd π hπ e]
  have hcast : (∑ i, (e i : ℕ∞)) = ((∑ i, e i : ℕ) : ℕ∞) := by
    simp [Nat.cast_sum]
  rw [hcast, ENat.toNat_natCast]

lemma lenR_killed_CyclicProd (π : R) (hπ : Irreducible π) (s : ℕ) {k : ℕ}
    (e : Fin k → ℕ) :
    lenR (R := R) (H3Class.killed π s (H3Class.CyclicProd π e)) =
      ∑ i, min (e i) s := by
  unfold lenR
  rw [H3Class.length_killed_CyclicProd π hπ s e]
  have hcast : (∑ i, (min (e i) s : ℕ∞)) =
      ((∑ i, min (e i) s : ℕ) : ℕ∞) := by
    calc
      (∑ i, min (e i : ℕ∞) (s : ℕ∞)) =
          ∑ i, ((min (e i) s : ℕ) : ℕ∞) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : e i ≤ s
        · rw [min_eq_left (show (e i : ℕ∞) ≤ (s : ℕ∞) from Nat.cast_le.mpr h),
            min_eq_left h]
        · have h' : s ≤ e i := le_of_not_ge h
          rw [min_eq_right (show (s : ℕ∞) ≤ (e i : ℕ∞) from Nat.cast_le.mpr h'),
            min_eq_right h']
      _ = ((∑ i, min (e i) s : ℕ) : ℕ∞) := by rw [Nat.cast_sum]
  rw [hcast, ENat.toNat_natCast]

end LengthArith

section LengthPiM

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- For `J ≥ πM`, `length(J) = length(πM) + dim_F(W)` where `W = J/πM`
inside `V = M/πM ≅ F^k`. -/
lemma lenR_eq_len_piM_add_finrank (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (J : Submodule R (H3Class.CyclicProd π e)) (hJ : piM π e ≤ J) :
    lenR (R := R) ↥J = lenR (R := R) ↥(piM π e) +
      Module.finrank (IsLocalRing.ResidueField R) ↥(Wsub π hπ e he J) := by
  let f : ↥J →ₗ[R] (Fin k → IsLocalRing.ResidueField R) :=
    (redMap π hπ e he).comp J.subtype
  let eKer : ↥(f.ker) ≃ₗ[R] ↥(piM π e) :=
    { toFun := fun x =>
        ⟨x.1.1, by
          rw [← redMap_ker π hπ e he]
          have hx0 : f x.1 = 0 := (LinearMap.mem_ker).mp x.2
          exact hx0⟩
      invFun := fun y =>
        ⟨⟨y.1, hJ y.2⟩, by
          rw [LinearMap.mem_ker]
          change redMap π hπ e he y.1 = 0
          have hy0 : y.1 ∈ LinearMap.ker (redMap π hπ e he) := by
            rw [redMap_ker]
            exact y.2
          exact (LinearMap.mem_ker).mp hy0⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro c x; apply Subtype.ext; rfl }
  have hM : Module.length R (H3Class.CyclicProd π e) ≠ ⊤ :=
    length_cyclicProd_ne_top π hπ e
  have hJlen : Module.length R ↥J ≠ ⊤ := length_submodule_ne_top hM J
  have hkerlen : Module.length R ↥(f.ker) ≠ ⊤ := length_submodule_ne_top hJlen f.ker
  have hquotlen : Module.length R (↥J ⧸ f.ker) ≠ ⊤ :=
    length_quotient_ne_top hJlen f.ker
  have hrange : lenR (R := R) ↥(f.range) =
      Module.finrank (IsLocalRing.ResidueField R) ↥(Wsub π hπ e he J) := by
    haveI : IsScalarTower R (IsLocalRing.ResidueField R) ↥(Wsub π hπ e he J) := by
      refine ⟨fun r c x => ?_⟩
      simp only [Algebra.smul_def, mul_smul]
      rfl
    let eR : ↥(f.range) ≃ₗ[R] ↥(Wsub π hπ e he J) :=
      { toFun := fun x =>
          ⟨x.1, by
            rw [mem_Wsub]
            obtain ⟨y, hy⟩ := (LinearMap.mem_range).mp x.2
            refine ⟨y.1, y.2, ?_⟩
            change redMap π hπ e he y.1 = x.1
            exact hy⟩
        invFun := fun y =>
          ⟨y.1, by
            rw [LinearMap.mem_range]
            have hy := (mem_Wsub π hπ e he J).mp y.2
            obtain ⟨x, hxJ, hx⟩ := hy
            refine ⟨⟨x, hxJ⟩, ?_⟩
            change redMap π hπ e he x = y.1
            exact hx⟩
        map_add' := by intro x y; apply Subtype.ext; rfl
        map_smul' := by intro r x; apply Subtype.ext; rfl }
    have hWR : Module.length R ↥(f.range) =
        Module.length R ↥(Wsub π hπ e he J) := eR.length_eq
    have hWlen : Module.length R ↥(Wsub π hπ e he J) =
        ((Module.finrank (IsLocalRing.ResidueField R)
          ↥(Wsub π hπ e he J) : ℕ) : ℕ∞) := by
      have h1 : Module.length R ↥(Wsub π hπ e he J) =
          Module.length (IsLocalRing.ResidueField R) ↥(Wsub π hπ e he J) :=
        Module.length_eq_of_surjective (R := IsLocalRing.ResidueField R)
          (M := ↥(Wsub π hπ e he J)) (S := R) (by
            rw [show algebraMap R (IsLocalRing.ResidueField R) =
              IsLocalRing.residue R from rfl]
            exact IsLocalRing.residue_surjective)
      rw [h1, Module.length_eq_finrank]
    unfold lenR
    rw [hWR, hWlen, ENat.toNat_natCast]
  calc
    lenR (R := R) ↥J =
        lenR (R := R) ↥(f.ker) + lenR (R := R) (↥J ⧸ f.ker) :=
      lenR_eq_add_quotient f.ker hkerlen hquotlen
    _ = lenR (R := R) ↥(piM π e) + lenR (R := R) (↥J ⧸ f.ker) := by
      rw [lenR_eq_of_equiv eKer]
    _ = lenR (R := R) ↥(piM π e) + lenR (R := R) ↥(f.range) := by
      rw [lenR_eq_of_equiv (LinearMap.quotKerEquivRange f)]
    _ = lenR (R := R) ↥(piM π e) +
          Module.finrank (IsLocalRing.ResidueField R) ↥(Wsub π hπ e he J) := by
      rw [hrange]

end LengthPiM

section LatticeLength

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma lenR_inf_add_lenR_sup {M : Type v} [AddCommGroup M] [Module R M]
    (hM : Module.length R M ≠ ⊤) (I K : Submodule R M) :
    lenR (R := R) ↥I + lenR (R := R) ↥K =
      lenR (R := R) ↥(I ⊓ K) + lenR (R := R) ↥(I ⊔ K) := by
  let S := I ⊔ K
  let Ks : Submodule R ↥S := K.comap S.subtype
  let Q := ↥S ⧸ Ks
  have hMfin : Module.length R ↥I ≠ ⊤ := length_submodule_ne_top hM I
  have hKfin : Module.length R ↥K ≠ ⊤ := length_submodule_ne_top hM K
  have hIfin : Module.length R ↥(I ⊓ K) ≠ ⊤ := length_submodule_ne_top hM _
  have hSfin : Module.length R ↥S ≠ ⊤ := length_submodule_ne_top hM S
  have hKsfin : Module.length R ↥Ks ≠ ⊤ := length_submodule_ne_top hSfin Ks
  have hQfin : Module.length R Q ≠ ⊤ := length_quotient_ne_top hSfin Ks
  let eKs : ↥K ≃ₗ[R] ↥Ks :=
    { toFun := fun x =>
        ⟨⟨x.1, Submodule.mem_sup_right x.2⟩, by
          change x.1 ∈ K
          exact x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl }
  have hKadd : lenR (R := R) ↥K = lenR (R := R) ↥Ks :=
    lenR_eq_of_equiv eKs
  have hSadd : lenR (R := R) ↥S = lenR (R := R) ↥Ks + lenR (R := R) Q :=
    lenR_eq_add_quotient Ks hKsfin hQfin
  let fI : ↥I →ₗ[R] ↥S :=
    { toFun := fun x => ⟨x.1, Submodule.mem_sup_left x.2⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }
  let g : ↥I →ₗ[R] Q := Ks.mkQ.comp fI
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Ks q
    obtain ⟨i, hiI, k, hkK, hik⟩ := Submodule.mem_sup.mp x.2
    refine ⟨⟨i, hiI⟩, ?_⟩
    change Submodule.Quotient.mk (⟨i, Submodule.mem_sup_left hiI⟩ : ↥S) =
      Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    have hmem : (⟨i, Submodule.mem_sup_left hiI⟩ : ↥S) - x ∈ Ks := by
      change (⟨i, Submodule.mem_sup_left hiI⟩ : ↥S) - x ∈ K.comap S.subtype
      rw [Submodule.mem_comap]
      change i - x.1 ∈ K
      have hsub : i - x.1 = -k := by rw [← hik]; abel
      rw [hsub]
      exact K.neg_mem hkK
    exact hmem
  let h : ↥(I ⊓ K) →ₗ[R] ↥I :=
    { toFun := fun y => ⟨y.1, y.2.1⟩
      map_add' := by intro a b; rfl
      map_smul' := by intro r a; rfl }
  have hh : Function.Injective h := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun z : ↥I => z.1) hab
  have hexact : Function.Exact (h : ↥(I ⊓ K) → ↥I) g := by
    rw [LinearMap.exact_iff]
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_range]
      have hx0 : g x = 0 := (LinearMap.mem_ker).mp hx
      have hxk : x.1 ∈ K := by
        have hmem : fI x ∈ Ks := by
          apply (Submodule.Quotient.mk_eq_zero Ks).mp
          change g x = 0
          exact hx0
        change fI x ∈ K.comap S.subtype at hmem
        rw [Submodule.mem_comap] at hmem
        exact hmem
      refine ⟨⟨x.1, ⟨x.2, hxk⟩⟩, ?_⟩
      apply Subtype.ext
      rfl
    · intro hx
      rw [LinearMap.mem_range] at hx
      obtain ⟨y, hy⟩ := hx
      rw [LinearMap.mem_ker]
      have hyval : y.1 = x.1 := congrArg Subtype.val hy
      have hxK : x.1 ∈ K := by
        rw [← hyval]
        exact y.2.2
      have hmem : fI x ∈ Ks := by
        change fI x ∈ K.comap S.subtype
        rw [Submodule.mem_comap]
        change x.1 ∈ K
        exact hxK
      change g x = 0
      change Submodule.Quotient.mk (fI x) = (0 : Q)
      exact (Submodule.Quotient.mk_eq_zero Ks).mpr hmem
  have hIadd : lenR (R := R) ↥I =
      lenR (R := R) ↥(I ⊓ K) + lenR (R := R) Q :=
    lenR_eq_add_of_exact h g hh hg hexact hIfin hQfin
  change lenR (R := R) ↥I + lenR (R := R) ↥K =
      lenR (R := R) ↥(I ⊓ K) + lenR (R := R) ↥S
  omega

end LatticeLength

section KilledI

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private noncomputable def killedIEquivInf (π : R) (t : ℕ) {k : ℕ} (e : Fin k → ℕ)
    (I : Submodule R (H3Class.CyclicProd π e)) :
    ↥(H3Class.killed π t ↥I) ≃ₗ[R]
      ↥(I ⊓ H3Class.killed π t (H3Class.CyclicProd π e)) where
  toFun := fun x =>
    ⟨x.1.1, by
      rw [Submodule.mem_inf]
      constructor
      · exact x.1.2
      · rw [H3Class.mem_killed]
        have hx0 : π ^ t • x.1 = 0 := (H3Class.mem_killed).mp x.2
        have hval := congrArg (fun z : ↥I => z.1) hx0
        simpa using hval⟩
  invFun := fun y =>
    ⟨⟨y.1, y.2.1⟩, by
      rw [H3Class.mem_killed]
      apply Subtype.ext
      have hy0 : π ^ t • y.1 = 0 := (H3Class.mem_killed).mp y.2.2
      simpa using hy0⟩
  map_add' := by intro x y; apply Subtype.ext; rfl
  map_smul' := by intro c x; apply Subtype.ext; rfl
  left_inv := by intro x; apply Subtype.ext; rfl
  right_inv := by intro y; apply Subtype.ext; rfl

lemma lenR_killed_I_eq_lenR_inf (π : R) (t : ℕ) {k : ℕ} (e : Fin k → ℕ)
    (I : Submodule R (H3Class.CyclicProd π e)) :
    lenR (R := R) ↥(H3Class.killed π t ↥I) =
      lenR (R := R) ↥(I ⊓ H3Class.killed π t (H3Class.CyclicProd π e)) :=
  lenR_eq_of_equiv (killedIEquivInf π t e I)

lemma lenR_sup_killed_add_rVal (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (I : Submodule R (H3Class.CyclicProd π e)) (t : ℕ)
    (hpiI : piM π e ≤ I) :
    lenR (R := R) ↥(I ⊔ H3Class.killed π t (H3Class.CyclicProd π e)) +
        rVal π hπ e he I t =
      lenR (R := R) ↥I +
        (Finset.univ.filter (fun i : Fin k => e i ≤ t)).card := by
  have hJ : piM π e ≤ I ⊔ H3Class.killed π t (H3Class.CyclicProd π e) :=
    le_trans hpiI le_sup_left
  have hJlen := lenR_eq_len_piM_add_finrank π hπ e he
    (I ⊔ H3Class.killed π t (H3Class.CyclicProd π e)) hJ
  have hIlen := lenR_eq_len_piM_add_finrank π hπ e he I hpiI
  have hWsup : Wsub π hπ e he (I ⊔ H3Class.killed π t (H3Class.CyclicProd π e)) =
      Wsub π hπ e he I ⊔ levelSub R e t :=
    Wsub_sup_killed_eq π hπ e he I t
  rw [hWsup] at hJlen
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (Wsub π hπ e he I) (levelSub R e t)
  have hinf : Module.finrank (IsLocalRing.ResidueField R)
      ↥(Wsub π hπ e he I ⊓ levelSub R e t) = rVal π hπ e he I t := rfl
  have hF : Module.finrank (IsLocalRing.ResidueField R) ↥(levelSub R e t) =
      (Finset.univ.filter (fun i : Fin k => e i ≤ t)).card :=
    finrank_levelSub π hπ e t
  rw [hinf, hF] at hmod
  omega

lemma lenR_killed_I_add_card (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (I : Submodule R (H3Class.CyclicProd π e)) (t : ℕ)
    (hpiI : piM π e ≤ I) :
    lenR (R := R) ↥(H3Class.killed π t ↥I) +
        (Finset.univ.filter (fun i : Fin k => e i ≤ t)).card =
      (∑ i, min (e i) t) + rVal π hπ e he I t := by
  have hM : Module.length R (H3Class.CyclicProd π e) ≠ ⊤ :=
    length_cyclicProd_ne_top π hπ e
  have hkI := lenR_killed_I_eq_lenR_inf π t e I
  have hint := lenR_inf_add_lenR_sup hM I
    (H3Class.killed π t (H3Class.CyclicProd π e))
  have hKlen := lenR_killed_CyclicProd π hπ t e
  have hsup := lenR_sup_killed_add_rVal π hπ e he I t hpiI
  omega

end KilledI

section FormulaEight

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma rVal_mono (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (I : Submodule R (H3Class.CyclicProd π e))
    {s t : ℕ} (hst : s ≤ t) :
    rVal π hπ e he I s ≤ rVal π hπ e he I t := by
  unfold rVal
  apply Submodule.finrank_mono
  intro x hx
  exact ⟨hx.1, (levelSub_mono hst) hx.2⟩

lemma card_eq_le_card_ge {k : ℕ} (e : Fin k → ℕ) (t : ℕ) :
    (Finset.univ.filter (fun i : Fin k => e i = t)).card ≤
      (Finset.univ.filter (fun i : Fin k => t ≤ e i)).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

lemma card_le_card_eq_step {k : ℕ} (e : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (Finset.univ.filter (fun i : Fin k => e i ≤ t)).card =
      (Finset.univ.filter (fun i : Fin k => e i ≤ t - 1)).card +
        (Finset.univ.filter (fun i : Fin k => e i = t)).card := by
  let S₁ := Finset.univ.filter (fun i : Fin k => e i ≤ t - 1)
  let S₂ := Finset.univ.filter (fun i : Fin k => e i = t)
  have hunion : Finset.univ.filter (fun i : Fin k => e i ≤ t) = S₁ ∪ S₂ := by
    ext i
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · intro h
      by_cases hlt : e i ≤ t - 1
      · exact Or.inl hlt
      · right; omega
    · rintro (h | h)
      · omega
      · omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

lemma sum_min_step {k : ℕ} (e : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (∑ i, min (e i) t) =
      (∑ i, min (e i) (t - 1)) +
        (Finset.univ.filter (fun i : Fin k => t ≤ e i)).card := by
  have hmin : ∀ i : Fin k, min (e i) t =
      min (e i) (t - 1) + (if t ≤ e i then 1 else 0) := by
    intro i
    by_cases hcase : t ≤ e i
    · rw [if_pos hcase]
      have h1 : min (e i) t = t := min_eq_right hcase
      have h2 : min (e i) (t - 1) = t - 1 := by
        apply min_eq_right
        omega
      rw [h1, h2]
      omega
    · rw [if_neg hcase]
      have hlt : e i ≤ t - 1 := by omega
      have h1 : min (e i) t = e i := min_eq_left (by omega)
      have h2 : min (e i) (t - 1) = e i := min_eq_left hlt
      rw [h1, h2, add_zero]
  calc
    (∑ i, min (e i) t) =
        ∑ i, (min (e i) (t - 1) + (if t ≤ e i then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hmin i
    _ = (∑ i, min (e i) (t - 1)) +
          (∑ i, if t ≤ e i then 1 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = (∑ i, min (e i) (t - 1)) +
          (Finset.univ.filter (fun i : Fin k => t ≤ e i)).card := by
      congr 1
      rw [Finset.card_filter]

/-- Formula (8), H3 / mo-487945: for `I ≤ CyclicProd π e` with `π M ≤ I`,
the type sequence of `I` is given by the cyclic-product counting terms plus
the successive differences of the flag dimensions
`r_s = dim_F(W ∩ F_s)`, where `W = I / πM` and
`F_s = span{ē_i | e_i ≤ s}`. -/
theorem typeSeq_I_eq_card_sub_card_add_rVal (π : R) (hπ : Irreducible π)
    {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (I : Submodule R (H3Class.CyclicProd π e)) (hpiI : piM π e ≤ I)
    {t : ℕ} (ht1 : 1 ≤ t) :
    H3Class.typeSeq π ↥I (t - 1) =
      (Finset.univ.filter (fun i : Fin k => t ≤ e i)).card -
        (Finset.univ.filter (fun i : Fin k => e i = t)).card +
        rVal π hπ e he I t - rVal π hπ e he I (t - 1) := by
  unfold H3Class.typeSeq
  rw [show t - 1 + 1 = t by omega]
  change lenR (R := R) ↥(H3Class.killed π t ↥I) -
      lenR (R := R) ↥(H3Class.killed π (t - 1) ↥I) = _
  have hk_t := lenR_killed_I_add_card π hπ e he I t hpiI
  have hk_prev := lenR_killed_I_add_card π hπ e he I (t - 1) hpiI
  have hS := sum_min_step e ht1
  have hf := card_le_card_eq_step e ht1
  have hr := rVal_mono π hπ e he I (show t - 1 ≤ t by omega)
  have hBA := card_eq_le_card_ge (k := k) e t
  omega

end FormulaEight

end H3IFormula

namespace H3ModFlags

section PrefixSuffix

variable {L : ℕ}

lemma sum_prefix_succ (f : Fin L → ℕ) (i : Fin L) :
    (∑ j : Fin L, if (j : ℕ) < (i : ℕ) + 1 then f j else 0) =
      (∑ j : Fin L, if (j : ℕ) < (i : ℕ) then f j else 0) + f i := by
  classical
  let A : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => (j : ℕ) < (i : ℕ))
  let B : Finset (Fin L) :=
    Finset.univ.filter (fun j : Fin L => (j : ℕ) < (i : ℕ) + 1)
  have hA : (∑ j : Fin L, if (j : ℕ) < (i : ℕ) then f j else 0) = ∑ j ∈ A, f j := by
    dsimp [A]
    rw [Finset.sum_filter]
  have hB : (∑ j : Fin L, if (j : ℕ) < (i : ℕ) + 1 then f j else 0) = ∑ j ∈ B, f j := by
    dsimp [B]
    rw [Finset.sum_filter]
  have hBins : B = insert i A := by
    ext j
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · intro h
      rcases h with rfl | hlt
      · omega
      · omega
  have hiA : i ∉ A := by simp [A]
  rw [hA, hB, hBins, Finset.sum_insert hiA]
  omega

lemma sum_suffix_step (f : Fin L → ℕ) (i : Fin L) :
    (∑ j : Fin L, if (i : ℕ) ≤ (j : ℕ) then f j else 0) =
      (∑ j : Fin L, if (i : ℕ) + 1 ≤ (j : ℕ) then f j else 0) + f i := by
  classical
  let A : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => (i : ℕ) ≤ (j : ℕ))
  let B : Finset (Fin L) :=
    Finset.univ.filter (fun j : Fin L => (i : ℕ) + 1 ≤ (j : ℕ))
  have hA : (∑ j : Fin L, if (i : ℕ) ≤ (j : ℕ) then f j else 0) = ∑ j ∈ A, f j := by
    dsimp [A]
    rw [Finset.sum_filter]
  have hB : (∑ j : Fin L, if (i : ℕ) + 1 ≤ (j : ℕ) then f j else 0) = ∑ j ∈ B, f j := by
    dsimp [B]
    rw [Finset.sum_filter]
  have hAins : A = insert i B := by
    ext j
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with heq | hlt
      · exact Or.inl (Fin.ext heq.symm)
      · exact Or.inr (by omega)
    · intro h
      rcases h with rfl | hle
      · omega
      · omega
  have hiB : i ∉ B := by simp [B]
  rw [hA, hB, hAins, Finset.sum_insert hiB]
  omega

end PrefixSuffix

section AbstractCounts

variable {F : Type u} [Field F] [Fintype F]
variable {V : Type v} [AddCommGroup V] [Module F V] [Module.Finite F V]

theorem card_subspaces_increasingFlag_increment
    {L : ℕ} (flag : ℕ → Submodule F V) (m w : Fin L → ℕ)
    (hF0 : flag 0 = ⊥) (hFL : flag L = ⊤)
    (hFmono : ∀ s < L, flag s ≤ flag (s + 1))
    (hm : ∀ s (hs : s < L),
      Module.finrank F ↥(flag (s + 1)) - Module.finrank F ↥(flag s) = m ⟨s, hs⟩) :
    Nat.card { W : Submodule F V // ∀ s ≤ L,
        Module.finrank F ↥(W ⊓ flag s) =
          ∑ i : Fin L, if (i : ℕ) < s then w i else 0 }
      = H3Hall.hallQuotientTerm (F := F) m w := by
  classical
  let mfun : ℕ → ℕ := fun s => if h : s < L then m ⟨s, h⟩ else 0
  let rfun : ℕ → ℕ := fun s =>
    ∑ i : Fin L, if (i : ℕ) < s then w i else 0
  have hm' : ∀ s < L,
      Module.finrank F ↥(flag (s + 1)) - Module.finrank F ↥(flag s) = mfun s := by
    intro s hs
    simp [mfun, hs, hm s hs]
  have hr0 : rfun 0 = 0 := by simp [rfun]
  have hrdiff : ∀ i : Fin L, rfun ((i : ℕ) + 1) - rfun (i : ℕ) = w i := by
    intro i
    have hstep : rfun ((i : ℕ) + 1) = rfun (i : ℕ) + w i := by
      dsimp [rfun]
      simpa using sum_prefix_succ (L := L) w i
    omega
  have hrmono : ∀ s < L, rfun s ≤ rfun (s + 1) := by
    intro s hs
    let i : Fin L := ⟨s, hs⟩
    have hstep : rfun (s + 1) = rfun s + w i := by
      dsimp [rfun]
      simpa [i] using sum_prefix_succ (L := L) w i
    omega
  have hdim : ∀ s ≤ L, Module.finrank F ↥(flag s) =
      ∑ i : Fin L, if (i : ℕ) < s then m i else 0 := by
    intro s hs
    induction s with
    | zero =>
        simp [hF0]
    | succ s ih =>
        have hsL : s < L := by omega
        have ih' := ih (by omega)
        have hle := Submodule.finrank_mono (hFmono s hsL)
        have hdiff := hm s hsL
        have hnext : Module.finrank F ↥(flag (s + 1)) =
            Module.finrank F ↥(flag s) + m ⟨s, hsL⟩ := by
          omega
        rw [hnext, ih']
        exact (sum_prefix_succ (L := L) m ⟨s, hsL⟩).symm
  have hcard := H3Hall.card_subspaces_increasingFlag (F := F) (V := V)
    L flag mfun rfun hF0 hFL hFmono hm' hr0 hrmono
  change Nat.card { W : Submodule F V // ∀ s ≤ L,
      Module.finrank F ↥(W ⊓ flag s) = rfun s }
    = H3Hall.hallQuotientTerm (F := F) m w
  rw [hcard]
  rw [Finset.prod_range]
  unfold H3Hall.hallQuotientTerm H3Hall.prefixLayer
  apply Finset.prod_congr rfl
  intro i hi
  have hiL : (i : ℕ) < L := i.isLt
  have hmval : mfun (i : ℕ) = m i := by simp [mfun, hiL]
  have hrdval : rfun ((i : ℕ) + 1) - rfun (i : ℕ) = w i := hrdiff i
  have hdimval : Module.finrank F ↥(flag (i : ℕ)) =
      ∑ j : Fin L, if (j : ℕ) < (i : ℕ) then m j else 0 :=
    hdim (i : ℕ) (by omega)
  have hwval : rfun (i : ℕ) =
      ∑ j : Fin L, if (j : ℕ) < (i : ℕ) then w j else 0 := rfl
  rw [hmval, hrdval, hdimval, hwval]

theorem card_subspaces_decreasingFlag_increment
    {L : ℕ} (flag : ℕ → Submodule F V) (m a : Fin L → ℕ)
    (hG0 : flag 0 = ⊤) (hGL : flag L = ⊥)
    (hGmono : ∀ s < L, flag (s + 1) ≤ flag s)
    (hm : ∀ s (hs : s < L),
      Module.finrank F ↥(flag s) - Module.finrank F ↥(flag (s + 1)) = m ⟨s, hs⟩) :
    Nat.card { K : Submodule F V // ∀ s ≤ L,
        Module.finrank F ↥(K ⊓ flag s) =
          ∑ i : Fin L, if s ≤ (i : ℕ) then a i else 0 }
      = H3Hall.hallSubmoduleTerm (F := F) m a := by
  classical
  let mfun : ℕ → ℕ := fun s => if h : s < L then m ⟨s, h⟩ else 0
  let dfun : ℕ → ℕ := fun s =>
    ∑ i : Fin L, if s ≤ (i : ℕ) then a i else 0
  have hm' : ∀ s < L,
      Module.finrank F ↥(flag s) - Module.finrank F ↥(flag (s + 1)) = mfun s := by
    intro s hs
    simp [mfun, hs, hm s hs]
  have hdL : dfun L = 0 := by
    dsimp [dfun]
    apply Finset.sum_eq_zero
    intro i hi
    have hnot : ¬ L ≤ (i : ℕ) := by omega
    simp [hnot]
  have hdmono : ∀ s < L, dfun (s + 1) ≤ dfun s := by
    intro s hs
    dsimp [dfun]
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : s + 1 ≤ (j : ℕ)
    · have h' : s ≤ (j : ℕ) := by omega
      simp [h, h']
    · by_cases h' : s ≤ (j : ℕ)
      · simp [h, h']
      · simp [h, h']
  have hdim_aux : ∀ n s, s ≤ L → L - s = n →
      Module.finrank F ↥(flag s) =
        ∑ i : Fin L, if s ≤ (i : ℕ) then m i else 0 := by
    intro n
    induction n with
    | zero =>
        intro s hs hsub
        have hsL : s = L := by omega
        rw [hsL, hGL]
        have hsum : (∑ i : Fin L, if L ≤ (i : ℕ) then m i else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hnot : ¬ L ≤ (i : ℕ) := by omega
          simp [hnot]
        rw [hsum]
        simp
    | succ n ih =>
        intro s hs hsub
        have hsL : s < L := by omega
        have hnext := ih (s + 1) (by omega) (by omega)
        have hle := Submodule.finrank_mono (hGmono s hsL)
        have hdiff := hm s hsL
        have hcur : Module.finrank F ↥(flag s) =
            Module.finrank F ↥(flag (s + 1)) + m ⟨s, hsL⟩ := by
          omega
        rw [hcur, hnext]
        exact (sum_suffix_step (L := L) m ⟨s, hsL⟩).symm
  have hdim : ∀ s ≤ L, Module.finrank F ↥(flag s) =
      ∑ i : Fin L, if s ≤ (i : ℕ) then m i else 0 := by
    intro s hs
    exact hdim_aux (L - s) s hs rfl
  have hddiff : ∀ i : Fin L,
      dfun (i : ℕ) - dfun ((i : ℕ) + 1) = a i := by
    intro i
    have hstep : dfun (i : ℕ) = dfun ((i : ℕ) + 1) + a i := by
      dsimp [dfun]
      simpa using sum_suffix_step (L := L) a i
    omega
  have hcard := H3Hall.card_subspaces_decreasingFlag (F := F) (V := V)
    L flag mfun dfun hG0 hGL hGmono hm' hdL hdmono
  change Nat.card { K : Submodule F V // ∀ s ≤ L,
      Module.finrank F ↥(K ⊓ flag s) = dfun s }
    = H3Hall.hallSubmoduleTerm (F := F) m a
  rw [hcard]
  rw [Finset.prod_range]
  unfold H3Hall.hallSubmoduleTerm H3Hall.suffixLayer
  apply Finset.prod_congr rfl
  intro i hi
  have hiL : (i : ℕ) < L := i.isLt
  have hmval : mfun (i : ℕ) = m i := by simp [mfun, hiL]
  have hddval : dfun (i : ℕ) - dfun ((i : ℕ) + 1) = a i := hddiff i
  have hdimval : Module.finrank F ↥(flag ((i : ℕ) + 1)) =
      ∑ j : Fin L, if (i : ℕ) < (j : ℕ) then m j else 0 := by
    rw [hdim ((i : ℕ) + 1) (by omega)]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : (i : ℕ) < (j : ℕ)
    · have h' : (i : ℕ) + 1 ≤ (j : ℕ) := by omega
      simp [h, h']
    · have h' : ¬ (i : ℕ) + 1 ≤ (j : ℕ) := by omega
      simp [h, h']
  have hdnext : dfun ((i : ℕ) + 1) =
      ∑ j : Fin L, if (i : ℕ) < (j : ℕ) then a j else 0 := by
    dsimp [dfun]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : (i : ℕ) < (j : ℕ)
    · have h' : (i : ℕ) + 1 ≤ (j : ℕ) := by omega
      simp [h, h']
    · have h' : ¬ (i : ℕ) + 1 ≤ (j : ℕ) := by omega
      simp [h, h']
  rw [hmval, hddval, hdimval, hdnext]

end AbstractCounts

end H3ModFlags

namespace H3ModFlags

section CoordinateModel

variable {F : Type u} [Field F]
variable {kexp : ℕ}

/-- Standard basis vector of `Fin kexp → F`. -/
private abbrev stdBasis (F : Type u) [Field F] (kexp : ℕ) (i : Fin kexp) :
    Fin kexp → F :=
  Pi.single i (1 : F)

lemma stdBasis_apply_same (kexp : ℕ) (i : Fin kexp) :
    stdBasis F kexp i i = 1 := by
  simp [stdBasis]

lemma stdBasis_apply_ne (kexp : ℕ) {i j : Fin kexp} (h : i ≠ j) :
    stdBasis F kexp i j = 0 := by
  simp [stdBasis, Pi.single_eq_of_ne (Ne.symm h)]

lemma stdBasis_linearIndependent (kexp : ℕ) :
    LinearIndependent F (stdBasis F kexp) := by
  exact Pi.linearIndependent_single_one (Fin kexp) F

lemma finrank_fin_fun (kexp : ℕ) :
    Module.finrank F (Fin kexp → F) = kexp := by
  rw [Module.finrank_fintype_fun_eq_card]
  simp

/-- The increasing coordinate flag: span of the standard basis vectors with
`e i ≤ s`. -/
private noncomputable def coordIncFlag (e : Fin kexp → ℕ) (s : ℕ) :
    Submodule F (Fin kexp → F) :=
  Submodule.span F
    {v : Fin kexp → F | ∃ i : Fin kexp, e i ≤ s ∧ v = stdBasis F kexp i}

/-- The decreasing coordinate flag: span of the standard basis vectors with
`s < e i`. -/
private noncomputable def coordDecFlag (e : Fin kexp → ℕ) (s : ℕ) :
    Submodule F (Fin kexp → F) :=
  Submodule.span F
    {v : Fin kexp → F | ∃ i : Fin kexp, s < e i ∧ v = stdBasis F kexp i}

lemma coordIncFlag_eq_spanSubset (e : Fin kexp → ℕ) (s : ℕ) :
    coordIncFlag (F := F) e s =
      Pi.spanSubset F {i : Fin kexp | e i ≤ s} := by
  unfold coordIncFlag Pi.spanSubset
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_image, Pi.basisFun_apply, stdBasis]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

lemma coordDecFlag_eq_spanSubset (e : Fin kexp → ℕ) (s : ℕ) :
    coordDecFlag (F := F) e s =
      Pi.spanSubset F {i : Fin kexp | s < e i} := by
  unfold coordDecFlag Pi.spanSubset
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_image, Pi.basisFun_apply, stdBasis]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

lemma mem_coordIncFlag {e : Fin kexp → ℕ} {s : ℕ} {v : Fin kexp → F} :
    v ∈ coordIncFlag (F := F) e s ↔ ∀ i, s < e i → v i = 0 := by
  rw [coordIncFlag_eq_spanSubset, Pi.mem_spanSubset_iff]
  constructor
  · intro h i hi
    exact h i (by simp [not_le.mpr hi])
  · intro h i hi
    have hi' : s < e i := by simpa using hi
    exact h i hi' 

lemma mem_coordDecFlag {e : Fin kexp → ℕ} {s : ℕ} {v : Fin kexp → F} :
    v ∈ coordDecFlag (F := F) e s ↔ ∀ i, e i ≤ s → v i = 0 := by
  rw [coordDecFlag_eq_spanSubset, Pi.mem_spanSubset_iff]
  constructor
  · intro h i hi
    exact h i (not_lt.mpr hi)
  · intro h i hi
    exact h i (le_of_not_gt hi)

lemma finrank_coordIncFlag (e : Fin kexp → ℕ) (s : ℕ) :
    Module.finrank F ↥(coordIncFlag (F := F) e s) =
      (Finset.univ.filter (fun i : Fin kexp => e i ≤ s)).card := by
  classical
  rw [coordIncFlag_eq_spanSubset, Pi.dim_spanSubset, Set.ncard_eq_toFinset_card']
  congr 1
  ext i
  simp

lemma finrank_coordDecFlag (e : Fin kexp → ℕ) (s : ℕ) :
    Module.finrank F ↥(coordDecFlag (F := F) e s) =
      (Finset.univ.filter (fun i : Fin kexp => s < e i)).card := by
  classical
  rw [coordDecFlag_eq_spanSubset, Pi.dim_spanSubset, Set.ncard_eq_toFinset_card']
  congr 1
  ext i
  simp

lemma coordIncFlag_mono {e : Fin kexp → ℕ} {s t : ℕ} (hst : s ≤ t) :
    coordIncFlag (F := F) e s ≤ coordIncFlag (F := F) e t := by
  intro v hv
  rw [mem_coordIncFlag] at hv ⊢
  intro i hi
  exact hv i (lt_of_le_of_lt hst hi)

lemma coordDecFlag_anti {e : Fin kexp → ℕ} {s t : ℕ} (hst : s ≤ t) :
    coordDecFlag (F := F) e t ≤ coordDecFlag (F := F) e s := by
  intro v hv
  rw [mem_coordDecFlag] at hv ⊢
  intro i hi
  exact hv i (le_trans hi hst)

lemma coordIncFlag_zero {e : Fin kexp → ℕ} (he : ∀ i, 1 ≤ e i) :
    coordIncFlag (F := F) e 0 = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [mem_coordIncFlag] at hv
  ext i
  simpa using hv i (by have := he i; omega)

lemma coordIncFlag_top {e : Fin kexp → ℕ} {L : ℕ} (hL : ∀ i, e i ≤ L) :
    coordIncFlag (F := F) e L = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [coordIncFlag_eq_spanSubset, Pi.mem_spanSubset_iff]
  intro i hi
  exact absurd (hL i) hi

lemma coordDecFlag_zero {e : Fin kexp → ℕ} (he : ∀ i, 1 ≤ e i) :
    coordDecFlag (F := F) e 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [coordDecFlag_eq_spanSubset]
  have hset : {i : Fin kexp | 0 < e i} = Set.univ := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    have := he i; omega
  rw [hset, Pi.mem_spanSubset_iff]
  intro i hi
  simp at hi

lemma coordDecFlag_top {e : Fin kexp → ℕ} {L : ℕ} (hL : ∀ i, e i ≤ L) :
    coordDecFlag (F := F) e L = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [mem_coordDecFlag] at hv
  ext i
  simpa using hv i (hL i)

end CoordinateModel

end H3ModFlags

namespace H3Field

/-- The residue field has the same cardinality as `R ⧸ (π)`. -/
lemma card_quot_span_eq_residueField {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (π : R) (hπ : Irreducible π) :
    Nat.card (R ⧸ Ideal.span ({π ^ 1} : Set R)) = Nat.card (IsLocalRing.ResidueField R) := by
  classical
  have hker : RingHom.ker (IsLocalRing.residue R) = Ideal.span ({π} : Set R) := by
    rw [IsLocalRing.ker_residue, hπ.maximalIdeal_eq]
  let e : (R ⧸ RingHom.ker (IsLocalRing.residue R)) ≃+* IsLocalRing.ResidueField R :=
    RingHom.quotientKerEquivOfSurjective (f := IsLocalRing.residue R) IsLocalRing.residue_surjective
  let e2 : (R ⧸ Ideal.span ({π} : Set R)) ≃+* (R ⧸ RingHom.ker (IsLocalRing.residue R)) :=
    Ideal.quotientEquiv (I := Ideal.span ({π} : Set R))
      (J := RingHom.ker (IsLocalRing.residue R)) (RingEquiv.refl R) (by simp [hker])
  have hpow : Ideal.span ({π ^ 1} : Set R) = Ideal.span ({π} : Set R) := by rw [pow_one]
  rw [hpow]
  exact Nat.card_congr (e2.trans e).toEquiv

end H3Field
namespace H3Bridges

open scoped BigOperators
open Submodule

section TypeSeqMonotone

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The intrinsic type sequence is nonincreasing. -/
lemma typeSeq_le_pred (π : R) (hπ : Irreducible π)
    (N : Type v) [AddCommGroup N] [Module R N] [Finite N] (s : ℕ) :
    H3Class.typeSeq π N (s + 1) ≤ H3Class.typeSeq π N s := by
  obtain ⟨r, e, he, ⟨eN⟩⟩ := H3Class.exists_cyclicProd_equiv_pos (R := R) π hπ N
  rw [H3Class.typeSeq_eq_of_linearEquiv π eN (s + 1),
      H3Class.typeSeq_eq_of_linearEquiv π eN s,
      H3Class.typeSeq_cyclicProd π hπ e, H3Class.typeSeq_cyclicProd π hπ e]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- The intrinsic type sequence is antitone in the index. -/
lemma typeSeq_antitone (π : R) (hπ : Irreducible π)
    (N : Type v) [AddCommGroup N] [Module R N] [Finite N] :
    Antitone (H3Class.typeSeq π N) := by
  apply antitone_nat_of_succ_le
  intro s
  exact typeSeq_le_pred π hπ N s

/-- If `N` is a cyclic product with all exponents at most `L`, then its type
sequence vanishes beyond `L`. -/
lemma typeSeq_eq_zero_of_lt_max (π : R) (hπ : Irreducible π)
    (N : Type v) [AddCommGroup N] [Module R N] [Finite N]
    (L : ℕ)
    (h : ∃ (r : ℕ) (e' : Fin r → ℕ), (∀ i, 1 ≤ e' i) ∧ (∀ i, e' i ≤ L) ∧
      Nonempty (N ≃ₗ[R] H3Class.CyclicProd π e'))
    (s : ℕ) (hs : L < s) : H3Class.typeSeq π N s = 0 := by
  obtain ⟨r, e', he', hle, ⟨eN⟩⟩ := h
  rw [H3Class.typeSeq_eq_of_linearEquiv π eN s,
      H3Class.typeSeq_cyclicProd π hπ e']
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have hi := hle i
  show ¬ (s + 1 ≤ e' i)
  omega

end TypeSeqMonotone

section ResidueBridge

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Pullback of an `F`-subspace of `F^k` along the coordinatewise reduction
map `M → F^k`. -/
private noncomputable def comapW (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i)
    (W : Submodule (IsLocalRing.ResidueField R)
      (Fin k → IsLocalRing.ResidueField R)) :
    Submodule R (H3Class.CyclicProd π e) where
  carrier := {x | H3IFormula.redMap π hπ e he x ∈ W}
  zero_mem' := by
    change H3IFormula.redMap π hπ e he 0 ∈ W
    rw [map_zero]
    exact W.zero_mem
  add_mem' := by
    intro x y hx hy
    change H3IFormula.redMap π hπ e he (x + y) ∈ W
    rw [map_add]
    exact W.add_mem hx hy
  smul_mem' := by
    intro r x hx
    change H3IFormula.redMap π hπ e he (r • x) ∈ W
    rw [map_smul]
    -- `r • v` and `IsLocalRing.residue R r • v` agree on the target
    have hres : IsLocalRing.residue R r = (algebraMap R (IsLocalRing.ResidueField R)) r := rfl
    rw [show r • H3IFormula.redMap π hπ e he x =
        IsLocalRing.residue R r • H3IFormula.redMap π hπ e he x from by
          rw [Algebra.smul_def]; rfl]
    exact W.smul_mem _ hx

/-- The submodule `π M` is contained in every pulled-back subspace. -/
lemma piM_le_comapW (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i)
    (W : Submodule (IsLocalRing.ResidueField R)
      (Fin k → IsLocalRing.ResidueField R)) :
    H3IFormula.piM π e ≤ comapW π hπ e he W := by
  intro x hx
  change H3IFormula.redMap π hπ e he x ∈ W
  have hker : x ∈ LinearMap.ker (H3IFormula.redMap π hπ e he) := by
    rw [H3IFormula.redMap_ker]
    exact hx
  have hzero : H3IFormula.redMap π hπ e he x = 0 := (LinearMap.mem_ker).mp hker
  rw [hzero]
  exact W.zero_mem

/-- The image in `F^k` of the pulled-back subspace is the original subspace. -/
lemma redMap_comap_Wsub (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i)
    (W : Submodule (IsLocalRing.ResidueField R)
      (Fin k → IsLocalRing.ResidueField R)) :
    H3IFormula.Wsub π hπ e he (comapW π hπ e he W) = W := by
  ext v
  constructor
  · intro hv
    rw [H3IFormula.mem_Wsub] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact hx
  · intro hv
    rw [H3IFormula.mem_Wsub]
    obtain ⟨x, hx⟩ := H3IFormula.redMap_surjective π hπ e he v
    refine ⟨x, ?_, hx⟩
    change H3IFormula.redMap π hπ e he x ∈ W
    rwa [hx]

/-- Pulling back the image subspace recovers any submodule containing `π M`. -/
lemma comapW_Wsub (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (I : Submodule R (H3Class.CyclicProd π e))
    (hI : H3IFormula.piM π e ≤ I) :
    comapW π hπ e he (H3IFormula.Wsub π hπ e he I) = I := by
  ext x
  constructor
  · intro hx
    change H3IFormula.redMap π hπ e he x ∈
      H3IFormula.Wsub π hπ e he I at hx
    rw [H3IFormula.mem_Wsub] at hx
    obtain ⟨y, hyI, hy⟩ := hx
    have hdiff : x - y ∈ H3IFormula.piM π e := by
      rw [← H3IFormula.redMap_ker π hπ e he, LinearMap.mem_ker, map_sub, hy, sub_self]
    have hxeq : x = (x - y) + y := by abel
    rw [hxeq]
    exact I.add_mem (hI hdiff) hyI
  · intro hxI
    change H3IFormula.redMap π hπ e he x ∈
      H3IFormula.Wsub π hπ e he I
    rw [H3IFormula.mem_Wsub]
    exact ⟨x, hxI, rfl⟩

/-- Order-isomorphism between submodules of `M` containing `π M` and
`F`-subspaces of `F^k`, via `W ↦ Wsub` and `I ↦ comapW`. -/
private noncomputable def admissibleRangeEquiv (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i) :
    {I : Submodule R (H3Class.CyclicProd π e) // H3IFormula.piM π e ≤ I} ≃
      Submodule (IsLocalRing.ResidueField R)
        (Fin k → IsLocalRing.ResidueField R) where
  toFun I := H3IFormula.Wsub π hπ e he I.1
  invFun W := ⟨comapW π hπ e he W, piM_le_comapW π hπ e he W⟩
  left_inv I := by
    apply Subtype.ext
    exact comapW_Wsub π hπ e he I.1 I.2
  right_inv W := redMap_comap_Wsub π hπ e he W

@[simp] lemma admissibleRangeEquiv_apply (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (I : {I : Submodule R (H3Class.CyclicProd π e) // H3IFormula.piM π e ≤ I}) :
    admissibleRangeEquiv π hπ e he I = H3IFormula.Wsub π hπ e he I.1 := rfl

@[simp] lemma admissibleRangeEquiv_symm_apply (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (W : Submodule (IsLocalRing.ResidueField R)
      (Fin k → IsLocalRing.ResidueField R)) :
    (admissibleRangeEquiv π hπ e he).symm W =
      ⟨comapW π hπ e he W, piM_le_comapW π hπ e he W⟩ := rfl

end ResidueBridge

section SocleBridge

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The socle `M[π]` of an `R`-module. -/
private noncomputable def socleSub (π : R) (M : Type v) [AddCommGroup M] [Module R M] :
    Submodule R M :=
  Submodule.torsionBy R M π

/-- The natural `R ⧸ (π)`-module structure on the socle. -/
private noncomputable instance socleSubModule (π : R) (M : Type v) [AddCommGroup M] [Module R M] :
    Module (R ⧸ Ideal.span ({π} : Set R)) (socleSub π M) :=
  (show Module.IsTorsionBy R (socleSub π M) π from by
    intro x
    apply Subtype.ext
    exact (Submodule.mem_torsionBy_iff (R := R) (M := M) (a := π) x.1).mp x.2).module (R := R)

private noncomputable def toSocleSubmodule (π : R) (M : Type v) [AddCommGroup M] [Module R M]
    (K : Submodule R M) : Submodule R (socleSub π M) :=
  K.comap (socleSub π M).subtype

lemma mem_toSocleSubmodule_iff (π : R) (M : Type v) [AddCommGroup M] [Module R M]
    (K : Submodule R M) (x : socleSub π M) :
    x ∈ toSocleSubmodule π M K ↔ (x : M) ∈ K := Iff.rfl

private noncomputable def toResidueSubspace (π : R) (M : Type v) [AddCommGroup M] [Module R M]
    (K : Submodule R (socleSub π M)) :
    Submodule (R ⧸ Ideal.span ({π} : Set R)) (socleSub π M) :=
  (Submodule.submodule_torsionBy_orderIso (a := π) (M := M)).symm K

private noncomputable def ofResidueSubspace (π : R) (M : Type v) [AddCommGroup M] [Module R M]
    (K : Submodule (R ⧸ Ideal.span ({π} : Set R)) (socleSub π M)) :
    Submodule R (socleSub π M) :=
  (Submodule.submodule_torsionBy_orderIso (a := π) (M := M)) K

lemma mem_toResidueSubspace_iff (π : R) (M : Type v) [AddCommGroup M] [Module R M]
    (K : Submodule R (socleSub π M)) (x : socleSub π M) :
    x ∈ toResidueSubspace π M K ↔ x ∈ K := by
  rfl

lemma mem_ofResidueSubspace_iff (π : R) (M : Type v) [AddCommGroup M] [Module R M]
    (K : Submodule (R ⧸ Ideal.span ({π} : Set R)) (socleSub π M)) (x : socleSub π M) :
    x ∈ ofResidueSubspace π M K ↔ x ∈ K := by
  rfl

lemma toResidueSubspace_symm (π : R) (M : Type v) [AddCommGroup M] [Module R M]
    (K : Submodule (R ⧸ Ideal.span ({π} : Set R)) (socleSub π M)) :
    toResidueSubspace π M (ofResidueSubspace π M K) = K := by
  ext x
  rfl

lemma ofResidueSubspace_toResidueSubspace (π : R) (M : Type v) [AddCommGroup M] [Module R M]
    (K : Submodule R (socleSub π M)) :
    ofResidueSubspace π M (toResidueSubspace π M K) = K := by
  ext x
  rfl

/-- The subspace over `R ⧸ (π)` attached to an `R`-submodule of the socle. -/
private noncomputable def submoduleToResidueSubspace (π : R) (M : Type v) [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hN : N ≤ socleSub π M) :
    Submodule (R ⧸ Ideal.span ({π} : Set R)) (socleSub π M) :=
  toResidueSubspace π M (toSocleSubmodule π M N)

lemma submoduleToResidueSubspace_eq (π : R) (M : Type v) [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hN : N ≤ socleSub π M) :
    submoduleToResidueSubspace π M N hN =
      toResidueSubspace π M (toSocleSubmodule π M N) := rfl

/-- Length bridge: for a finite `π`-torsion module, its `R`-length equals
its `R ⧸ (π)`-dimension. -/
lemma length_toNat_eq_finrank_isTorsionBy (π : R) (hπ : Irreducible π)
    {N : Type v} [AddCommGroup N] [Module R N] [Finite N]
    (hN : Module.IsTorsionBy R N π) :
    (Module.length R N).toNat =
      @Module.finrank (R ⧸ Ideal.span {π}) N _ _
        (hN.module (R := R)) := by
  classical
  have hmax : (Ideal.span ({π} : Set R)).IsMaximal := by
    rw [← hπ.maximalIdeal_eq]; infer_instance
  let K := R ⧸ Ideal.span ({π} : Set R)
  let : Field K := Ideal.Quotient.field _
  letI : Module K N := hN.module (R := R)
  haveI : Module.Finite K N := Module.Finite.of_finite
  have hlen : Module.length R N = Module.length K N := by
    refine Module.length_eq_of_surjective (S := R) (R := K) (M := N) ?_
    exact Ideal.Quotient.mk_surjective
  rw [hlen, Module.length_eq_finrank]
  simp only [ENat.toNat_natCast]
  change Module.finrank K N = Module.finrank (R ⧸ Ideal.span {π}) N
  rfl

/-- The `R ⧸ (π)`-linear equivalence between an admissible kernel inside the
socle and its corresponding subspace of the socle. -/
lemma finrank_isTorsionBy_eq_finrank_subspace
    (π : R) (hπ : Irreducible π) {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hN : N ≤ socleSub π M) :
    @Module.finrank (R ⧸ Ideal.span {π}) N _ _
        ((show Module.IsTorsionBy R N π from by
          intro x; apply Subtype.ext
          exact (Submodule.mem_torsionBy_iff (R := R) (M := M) (a := π) x.1).mp
            (hN x.2)).module (R := R)) =
      Module.finrank (R ⧸ Ideal.span {π})
        ↥(toResidueSubspace π M (toSocleSubmodule π M N)) := by
  classical
  let K := R ⧸ Ideal.span ({π} : Set R)
  let hT : Module.IsTorsionBy R N π := by
    intro x; apply Subtype.ext
    exact (Submodule.mem_torsionBy_iff (R := R) (M := M) (a := π) x.1).mp (hN x.2)
  letI : Module K N := hT.module (R := R)
  let target := toResidueSubspace π M (toSocleSubmodule π M N)
  let e : N ≃ₗ[K] ↥target :=
    { toFun := fun x =>
        ⟨⟨x.1, hN x.2⟩, by
          rw [mem_toResidueSubspace_iff, mem_toSocleSubmodule_iff]
          exact x.2⟩
      invFun := fun z =>
        ⟨z.1.1, by
          have hz : z.1 ∈ toSocleSubmodule π M N := (mem_toResidueSubspace_iff π M _ z.1).mp z.2
          exact (mem_toSocleSubmodule_iff π M N z.1).mp hz⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply Subtype.ext
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        have hS : Module.IsTorsionBy R (socleSub π M) π := by
          intro y
          apply Subtype.ext
          exact (Submodule.mem_torsionBy_iff (R := R) (M := M) (a := π) y.1).mp y.2
        have h1 : ((Ideal.Quotient.mk (Ideal.span {π}) r) • x).1 = r • x.1 := by
          simpa using congrArg Subtype.val (Module.IsTorsionBy.mk_smul hT r x)
        have h2 : ((Ideal.Quotient.mk (Ideal.span {π}) r) • (⟨x.1, hN x.2⟩ : socleSub π M)) =
            r • (⟨x.1, hN x.2⟩ : socleSub π M) :=
          Module.IsTorsionBy.mk_smul hS r _
        rw [h1]
        simp only [RingHom.id_apply, Submodule.coe_smul]
        change r • x.1 = ((Ideal.Quotient.mk (Ideal.span {π}) r) •
          (⟨x.1, hN x.2⟩ : socleSub π M) : socleSub π M).1
        rw [h2]
        rfl
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro z; apply Subtype.ext; apply Subtype.ext; rfl }
  exact LinearEquiv.finrank_eq e

/-- Length-to-finite-rank bridge for a submodule of the socle. -/
lemma length_toNat_eq_finrank_subspace (π : R) (hπ : Irreducible π)
    {M : Type v} [AddCommGroup M] [Module R M] [Finite M]
    (N : Submodule R M) (hN : N ≤ socleSub π M) :
    (Module.length R N).toNat =
      Module.finrank (R ⧸ Ideal.span ({π} : Set R))
        ↥(toResidueSubspace π M (toSocleSubmodule π M N)) := by
  have hT : Module.IsTorsionBy R N π := by
    intro x; apply Subtype.ext
    exact (Submodule.mem_torsionBy_iff (R := R) (M := M) (a := π) x.1).mp (hN x.2)
  haveI : Finite N := Subtype.finite
  rw [length_toNat_eq_finrank_isTorsionBy π hπ hT]
  exact finrank_isTorsionBy_eq_finrank_subspace π hπ N hN

end SocleBridge

end H3Bridges

namespace H3LeadI

open scoped BigOperators
open H3Hall

section IFiber

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma isAdmissibleRange_iff_piM_le (π : R) {k : ℕ} (e : Fin k → ℕ)
    (I : Submodule R (H3Class.CyclicProd π e)) :
    H3Pair.IsAdmissibleRange π I ↔ H3IFormula.piM π e ≤ I := by
  constructor
  · intro hI x hx
    rw [H3IFormula.piM, LinearMap.mem_range] at hx
    obtain ⟨y, rfl⟩ := hx
    exact hI y
  · intro hI y
    exact hI (LinearMap.mem_range.mpr ⟨y, rfl⟩)

lemma levelSub_top_of_sup {k : ℕ} (e : Fin k → ℕ) :
    H3IFormula.levelSub R e (H3Final.h3LevelMax e) = ⊤ := by
  ext v
  rw [H3IFormula.mem_levelSub]
  simp only [Submodule.mem_top, iff_true]
  intro i hi
  exfalso
  have hle : e i ≤ H3Final.h3LevelMax e := by
    unfold H3Final.h3LevelMax
    exact Finset.le_sup (f := e) (Finset.mem_univ i)
  omega

lemma h3LayerMult_eq_filter_card {k : ℕ} (e : Fin k → ℕ)
    (i : Fin (H3Final.h3LevelMax e)) :
    H3Final.h3LayerMult e i =
      (Finset.univ.filter (fun j : Fin k => e j = (i : ℕ) + 1)).card := by
  rfl

lemma card_filter_le_succ_eq {k : ℕ} (e : Fin k → ℕ) (s : ℕ) :
    (Finset.univ.filter (fun i : Fin k => e i ≤ s + 1)).card =
      (Finset.univ.filter (fun i : Fin k => e i ≤ s)).card +
        (Finset.univ.filter (fun i : Fin k => e i = s + 1)).card := by
  classical
  let S₁ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => e i ≤ s)
  let S₂ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => e i = s + 1)
  have hunion : Finset.univ.filter (fun i : Fin k => e i ≤ s + 1) = S₁ ∪ S₂ := by
    ext i
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

lemma prefix_w_iff_diff {L : ℕ} (r : ℕ → ℕ) (hr0 : r 0 = 0)
    (hmono : ∀ s, r s ≤ r (s + 1)) (w : Fin L → ℕ) :
    (∀ i : Fin L, r ((i : ℕ) + 1) - r (i : ℕ) = w i) ↔
      (∀ s ≤ L, r s = ∑ i : Fin L, if (i : ℕ) < s then w i else 0) := by
  constructor
  · intro hdiff s hs
    induction s with
    | zero =>
        rw [hr0]
        symm
        apply Finset.sum_eq_zero
        intro i hi
        have hnot : ¬ (i : ℕ) < 0 := by omega
        simp [hnot]
    | succ s ih =>
        have hsL : s < L := by omega
        have ih' := ih (by omega)
        have hle := hmono s
        have hd := hdiff ⟨s, hsL⟩
        have hnext : r (s + 1) = r s + w ⟨s, hsL⟩ := by
          change r (s + 1) - r s = w ⟨s, hsL⟩ at hd
          omega
        rw [hnext, ih']
        have hstep := H3ModFlags.sum_prefix_succ (L := L) w ⟨s, hsL⟩
        simpa using hstep.symm
  · intro hpref i
    have h1 := hpref ((i : ℕ) + 1) (by omega)
    have h0 := hpref (i : ℕ) (by omega)
    have hstep := H3ModFlags.sum_prefix_succ (L := L) w i
    have hlt := hmono (i : ℕ)
    rw [h1, h0, hstep]
    omega

end IFiber

section ICount

variable [Fintype (IsLocalRing.ResidueField R)]

theorem card_admissibleRange_wI_eq (π : R) (hπ : Irreducible π)
    {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (w : Fin (H3Final.h3LevelMax e) → ℕ) :
    Nat.card {I : {I : Submodule R (H3Class.CyclicProd π e) //
        H3Pair.IsAdmissibleRange π I} //
      ∀ i : Fin (H3Final.h3LevelMax e),
        H3IFormula.rVal π hπ e he I.1 ((i : ℕ) + 1) -
          H3IFormula.rVal π hπ e he I.1 (i : ℕ) = w i} =
      H3Hall.hallQuotientTerm (F := IsLocalRing.ResidueField R)
        (H3Final.h3LayerMult e) w := by
  classical
  have hF0 : H3IFormula.levelSub R e 0 = ⊥ :=
    H3IFormula.levelSub_zero (R := R) e he
  have hFL : H3IFormula.levelSub R e (H3Final.h3LevelMax e) = ⊤ :=
    levelSub_top_of_sup (R := R) e
  have hFmono : ∀ s < H3Final.h3LevelMax e,
      H3IFormula.levelSub R e s ≤ H3IFormula.levelSub R e (s + 1) := by
    intro s hs
    exact H3IFormula.levelSub_mono (Nat.le_succ s)
  have hm : ∀ s (hs : s < H3Final.h3LevelMax e),
      Module.finrank (IsLocalRing.ResidueField R)
          ↥(H3IFormula.levelSub R e (s + 1)) -
        Module.finrank (IsLocalRing.ResidueField R)
          ↥(H3IFormula.levelSub R e s) =
        H3Final.h3LayerMult e ⟨s, hs⟩ := by
    intro s hs
    rw [H3IFormula.finrank_levelSub π hπ e (s + 1),
      H3IFormula.finrank_levelSub π hπ e s]
    have hcard := card_filter_le_succ_eq e s
    have hlayer : H3Final.h3LayerMult e ⟨s, hs⟩ =
        (Finset.univ.filter (fun i : Fin k => e i = s + 1)).card :=
      h3LayerMult_eq_filter_card e ⟨s, hs⟩
    rw [hlayer]
    omega
  have hcard := H3ModFlags.card_subspaces_increasingFlag_increment
    (F := IsLocalRing.ResidueField R) (V := Fin k → IsLocalRing.ResidueField R)
    (L := H3Final.h3LevelMax e) (flag := fun s => H3IFormula.levelSub R e s)
    (m := H3Final.h3LayerMult e) (w := w) hF0 hFL hFmono hm
  rw [← hcard]
  -- Equivalence between the I-side subtype and the subspace subtype

  let L := H3Final.h3LevelMax e
  let F := IsLocalRing.ResidueField R
  let pI : {I : Submodule R (H3Class.CyclicProd π e) //
      H3Pair.IsAdmissibleRange π I} ≃
      Submodule F (Fin k → F) :=
    { toFun := fun I => H3IFormula.Wsub π hπ e he I.1
      invFun := fun W => ⟨((H3Bridges.admissibleRangeEquiv π hπ e he).symm W).1, by
        rw [isAdmissibleRange_iff_piM_le]
        exact ((H3Bridges.admissibleRangeEquiv π hπ e he).symm W).2⟩
      left_inv := by
        rintro ⟨I, hI⟩
        apply Subtype.ext
        have h := (H3Bridges.admissibleRangeEquiv π hπ e he).left_inv
          ⟨I, (isAdmissibleRange_iff_piM_le π e I).mp hI⟩
        simpa using congrArg Subtype.val h
      right_inv := by
        intro W
        exact (H3Bridges.admissibleRangeEquiv π hπ e he).right_inv W }
  have hprop : ∀ (I : {I : Submodule R (H3Class.CyclicProd π e) //
      H3Pair.IsAdmissibleRange π I}),
      (∀ i : Fin L, H3IFormula.rVal π hπ e he I.1 ((i : ℕ) + 1) -
        H3IFormula.rVal π hπ e he I.1 (i : ℕ) = w i) ↔
      (∀ s ≤ L, Module.finrank F ↥(pI I ⊓ H3IFormula.levelSub R e s) =
        ∑ i : Fin L, if (i : ℕ) < s then w i else 0) := by
    intro I
    have hp := prefix_w_iff_diff (L := L) (r := H3IFormula.rVal π hπ e he I.1)
      (H3IFormula.rVal_zero π hπ e he I.1)
      (fun s => H3IFormula.rVal_mono π hπ e he I.1 (Nat.le_succ s)) w
    exact hp
  exact Nat.card_congr (Equiv.subtypeEquiv pI hprop)


end ICount

end H3LeadI
namespace H3LeadIExtra

open scoped BigOperators
open Finset

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- `lambdaPrimeFromLayers m s` counts the parts of `e` that are at least `s`. -/
lemma lambdaPrimeFromLayers_eq_card_ge {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (s : ℕ) :
    H3Hall.lambdaPrimeFromLayers (H3Final.h3LayerMult e) s =
      (Finset.univ.filter (fun j : Fin k => s ≤ e j)).card := by
  classical
  let L := H3Final.h3LevelMax e
  have hdisj : Set.PairwiseDisjoint
      (Finset.univ.filter (fun i : Fin L => s ≤ (i : ℕ) + 1))
      (fun i : Fin L => Finset.univ.filter (fun j : Fin k => e j = (i : ℕ) + 1)) := by
    intro i _ j _ hij
    change Disjoint
      (Finset.univ.filter (fun x : Fin k => e x = (i : ℕ) + 1))
      (Finset.univ.filter (fun x : Fin k => e x = (j : ℕ) + 1))
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    apply hij
    apply Fin.ext
    omega
  have hpart : Finset.univ.filter (fun j : Fin k => s ≤ e j) =
      (Finset.univ.filter (fun i : Fin L => s ≤ (i : ℕ) + 1)).biUnion
        (fun i : Fin L => Finset.univ.filter (fun j : Fin k => e j = (i : ℕ) + 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hj
      have hle : e j ≤ L := by
        dsimp only [L]
        exact Finset.le_sup (f := e) (Finset.mem_univ j)
      have hpos := he j
      refine ⟨⟨e j - 1, by omega⟩, ?_, ?_⟩
      · simp only
        omega
      · simp only
        omega
    · rintro ⟨i, hi, hji⟩
      omega
  rw [H3Hall.lambdaPrimeFromLayers, ← Finset.sum_filter]
  simp only [H3Final.h3LayerMult]
  rw [hpart, Finset.card_biUnion hdisj]

lemma levelSub_eq_top_of_ge_L {k : ℕ} (e : Fin k → ℕ)
    {s : ℕ} (hs : H3Final.h3LevelMax e ≤ s) :
    H3IFormula.levelSub R e s = ⊤ := by
  have hle := H3IFormula.levelSub_mono (R := R) (e := e) hs
  rw [H3LeadI.levelSub_top_of_sup (R := R) e] at hle
  exact top_le_iff.mp hle

lemma rVal_mono (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (I : Submodule R (H3Class.CyclicProd π e))
    {s t : ℕ} (hst : s ≤ t) :
    H3IFormula.rVal π hπ e he I s ≤ H3IFormula.rVal π hπ e he I t :=
  H3IFormula.rVal_mono π hπ e he I hst

lemma rVal_eq_of_ge_L (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (I : Submodule R (H3Class.CyclicProd π e))
    {s : ℕ} (hs : H3Final.h3LevelMax e ≤ s) :
    H3IFormula.rVal π hπ e he I s =
      H3IFormula.rVal π hπ e he I (H3Final.h3LevelMax e) := by
  unfold H3IFormula.rVal
  rw [levelSub_eq_top_of_ge_L (R := R) e hs,
    H3LeadI.levelSub_top_of_sup (R := R) e]

/-- Formula (8) rewritten in terms of the conjugate partition `μ' = μ'_W`. -/
theorem typeSeq_I_eq_muPrimeW (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (I : Submodule R (H3Class.CyclicProd π e))
    (hI : H3Pair.IsAdmissibleRange π I)
    (t : Fin (H3Final.h3LevelMax e)) :
    H3Class.typeSeq π ↥I (t : ℕ) =
      H3Final.muPrimeW e
        (fun i => H3IFormula.rVal π hπ e he I ((i : ℕ) + 1) -
          H3IFormula.rVal π hπ e he I (i : ℕ)) t := by
  have hpiI := (H3LeadI.isAdmissibleRange_iff_piM_le π e I).mp hI
  have hform := H3IFormula.typeSeq_I_eq_card_sub_card_add_rVal π hπ e he I hpiI
    (t := (t : ℕ) + 1) (by omega)
  rw [show (t : ℕ) + 1 - 1 = (t : ℕ) by omega] at hform
  rw [hform]
  unfold H3Final.muPrimeW
  rw [lambdaPrimeFromLayers_eq_card_ge e he ((t : ℕ) + 2)]
  have hsplit : Finset.univ.filter (fun j : Fin k => (t : ℕ) + 1 ≤ e j) =
      Finset.univ.filter (fun j : Fin k => e j = (t : ℕ) + 1) ∪
      Finset.univ.filter (fun j : Fin k => (t : ℕ) + 2 ≤ e j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => e j = (t : ℕ) + 1))
      (Finset.univ.filter (fun j : Fin k => (t : ℕ) + 2 ≤ e j)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hcard : (Finset.univ.filter (fun j : Fin k => (t : ℕ) + 1 ≤ e j)).card =
      (Finset.univ.filter (fun j : Fin k => e j = (t : ℕ) + 1)).card +
      (Finset.univ.filter (fun j : Fin k => (t : ℕ) + 2 ≤ e j)).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hdiff : (Finset.univ.filter (fun j : Fin k => (t : ℕ) + 1 ≤ e j)).card -
      (Finset.univ.filter (fun j : Fin k => e j = (t : ℕ) + 1)).card =
      (Finset.univ.filter (fun j : Fin k => (t : ℕ) + 2 ≤ e j)).card := by
    omega
  have hrmono := H3IFormula.rVal_mono π hπ e he I
    (s := (t : ℕ)) (t := (t : ℕ) + 1) (Nat.le_succ (t : ℕ))
  rw [hdiff]
  dsimp only
  omega

/-- The type sequence of an admissible range vanishes at and above the top
exponent level. -/
theorem typeSeq_I_eq_zero_ge_L (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (I : Submodule R (H3Class.CyclicProd π e))
    (hI : H3Pair.IsAdmissibleRange π I)
    {t : ℕ} (ht : H3Final.h3LevelMax e ≤ t) :
    H3Class.typeSeq π ↥I t = 0 := by
  have hpiI := (H3LeadI.isAdmissibleRange_iff_piM_le π e I).mp hI
  have hform := H3IFormula.typeSeq_I_eq_card_sub_card_add_rVal π hπ e he I hpiI
    (t := t + 1) (by omega)
  rw [show t + 1 - 1 = t by omega] at hform
  rw [hform]
  have hgtop : ∀ s, H3Final.h3LevelMax e ≤ s →
      H3IFormula.levelSub R e s = ⊤ :=
    fun s hs => levelSub_eq_top_of_ge_L (R := R) e hs
  have hr : H3IFormula.rVal π hπ e he I t =
      H3IFormula.rVal π hπ e he I (t + 1) := by
    unfold H3IFormula.rVal
    rw [hgtop t ht, hgtop (t + 1) (by omega)]
  have hge : Finset.univ.filter (fun i : Fin k => t + 1 ≤ e i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hi
    have hleL : e i ≤ H3Final.h3LevelMax e := by
      dsimp only [H3Final.h3LevelMax]
      exact Finset.le_sup (f := e) (Finset.mem_univ i)
    omega
  have heq : Finset.univ.filter (fun i : Fin k => e i = t + 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hi
    have hleL : e i ≤ H3Final.h3LevelMax e := by
      dsimp only [H3Final.h3LevelMax]
      exact Finset.le_sup (f := e) (Finset.mem_univ i)
    omega
  rw [hge, heq, hr]
  simp

/-- The admissible fiber condition (increments of `rVal` equal `w`) is equivalent
to the full type-sequence formula with `μ' = μ'_W`. -/
theorem rVal_increments_iff_typeSeq (π : R) (hπ : Irreducible π) {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (I : Submodule R (H3Class.CyclicProd π e))
    (hI : H3Pair.IsAdmissibleRange π I)
    (w : Fin (H3Final.h3LevelMax e) → ℕ) :
    (∀ i : Fin (H3Final.h3LevelMax e),
        H3IFormula.rVal π hπ e he I ((i : ℕ) + 1) -
          H3IFormula.rVal π hπ e he I (i : ℕ) = w i) ↔
      (∀ t : ℕ,
        H3Class.typeSeq π ↥I t =
          if h : t < H3Final.h3LevelMax e then
            H3Final.muPrimeW e w ⟨t, h⟩
          else 0) := by
  constructor
  · intro hinc t
    by_cases ht : t < H3Final.h3LevelMax e
    · have hw : (fun i : Fin (H3Final.h3LevelMax e) =>
          H3IFormula.rVal π hπ e he I ((i : ℕ) + 1) -
            H3IFormula.rVal π hπ e he I (i : ℕ)) = w := funext hinc
      have h := typeSeq_I_eq_muPrimeW π hπ e he I hI ⟨t, ht⟩
      dsimp only at h
      rw [hw] at h
      simpa [ht] using h
    · have hge : H3Final.h3LevelMax e ≤ t := by omega
      have h := typeSeq_I_eq_zero_ge_L π hπ e he I hI hge
      simpa [ht] using h
  · intro hseq i
    have hpiI := (H3LeadI.isAdmissibleRange_iff_piM_le π e I).mp hI
    have hform := H3IFormula.typeSeq_I_eq_card_sub_card_add_rVal π hπ e he I hpiI
      (t := (i : ℕ) + 1) (by omega)
    rw [show (i : ℕ) + 1 - 1 = (i : ℕ) by omega] at hform
    have hti : H3Class.typeSeq π ↥I (i : ℕ) = H3Final.muPrimeW e w i := by
      have h := hseq (i : ℕ)
      simpa [i.isLt] using h
    have hmu : H3Final.muPrimeW e w i =
        (Finset.univ.filter (fun j : Fin k => (i : ℕ) + 2 ≤ e j)).card + w i := by
      unfold H3Final.muPrimeW
      rw [lambdaPrimeFromLayers_eq_card_ge e he ((i : ℕ) + 2)]
    have hsplit : Finset.univ.filter (fun j : Fin k => (i : ℕ) + 1 ≤ e j) =
        Finset.univ.filter (fun j : Fin k => e j = (i : ℕ) + 1) ∪
        Finset.univ.filter (fun j : Fin k => (i : ℕ) + 2 ≤ e j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => e j = (i : ℕ) + 1))
        (Finset.univ.filter (fun j : Fin k => (i : ℕ) + 2 ≤ e j)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hcard : (Finset.univ.filter (fun j : Fin k => (i : ℕ) + 1 ≤ e j)).card =
        (Finset.univ.filter (fun j : Fin k => e j = (i : ℕ) + 1)).card +
        (Finset.univ.filter (fun j : Fin k => (i : ℕ) + 2 ≤ e j)).card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hdiff : (Finset.univ.filter (fun j : Fin k => (i : ℕ) + 1 ≤ e j)).card -
        (Finset.univ.filter (fun j : Fin k => e j = (i : ℕ) + 1)).card =
        (Finset.univ.filter (fun j : Fin k => (i : ℕ) + 2 ≤ e j)).card := by
      omega
    have hrmono := H3IFormula.rVal_mono π hπ e he I
      (s := (i : ℕ)) (t := (i : ℕ) + 1) (Nat.le_succ (i : ℕ))
    rw [hti, hmu] at hform
    rw [hdiff] at hform
    omega

end H3LeadIExtra


namespace OMA.R_mo_487945_R1_H3_R1

open OMA.S_mo_487945
open OMA.R_mo_487945_R1

/-- The K-side box increment attached to an admissible kernel `K`. -/
private noncomputable def wK {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) {k : ℕ} (e : Fin k → ℕ) (K : Submodule R (H3Class.CyclicProd π e))
    (i : Fin (H3Final.h3LevelMax e)) : ℕ :=
  H3Final.h3LayerMult e i -
    (H3KFormula.flagDim π e K i - H3KFormula.flagDim π e K ((i : ℕ) + 1))

/-- The I-side increment attached to an admissible range submodule `I`. -/
private noncomputable def wI {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (I : Submodule R (H3Class.CyclicProd π e))
    (i : Fin (H3Final.h3LevelMax e)) : ℕ :=
  H3IFormula.rVal π hπ e he I ((i : ℕ) + 1) - H3IFormula.rVal π hπ e he I (i : ℕ)

/-- H1: the K-side fiber count and the three K-side bridges used by `main`. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) [Finite (H3Class.DVRQuot π 1)]
    [Fintype (IsLocalRing.ResidueField R)]
    {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    [Finite (H3Class.CyclicProd π e)]
    [Module.Finite R (H3Class.CyclicProd π e)],
    (∀ (w : Fin (H3Final.h3LevelMax e) → ℕ)
        (hw : ∀ i, w i ≤ H3Final.h3LayerMult e i),
      Nat.card {K : {K : Submodule R (H3Class.CyclicProd π e) //
          H3Pair.IsAdmissibleKernel π K} //
        ∀ i : Fin (H3Final.h3LevelMax e),
          H3Final.h3LayerMult e i -
            (H3KFormula.flagDim π e K.1 i -
              H3KFormula.flagDim π e K.1 ((i : ℕ) + 1)) = w i} =
      H3Hall.hallSubmoduleTerm (F := IsLocalRing.ResidueField R)
        (H3Final.h3LayerMult e) (fun i => H3Final.h3LayerMult e i - w i))
    ∧
    (∀ (K : Submodule R (H3Class.CyclicProd π e)),
        H3Pair.IsAdmissibleKernel π K →
        ∀ i : Fin (H3Final.h3LevelMax e),
          H3KFormula.flagDim π e K i -
              H3KFormula.flagDim π e K ((i : ℕ) + 1) ≤
            H3Final.h3LayerMult e i)
    ∧
    (∀ (K : Submodule R (H3Class.CyclicProd π e)),
        H3Pair.IsAdmissibleKernel π K →
        ∀ t : ℕ,
          H3Class.typeSeq π (H3Class.CyclicProd π e ⧸ K) t =
            if h : t < H3Final.h3LevelMax e then
              H3Final.muPrimeW e (wK π e K) ⟨t, h⟩
            else 0)
    ∧
    (∀ (K : Submodule R (H3Class.CyclicProd π e)),
        (hK : H3Pair.IsAdmissibleKernel π K) →
        H3Final.ellW e (wK π e K) =
          H3Pair.kernelDim π hπ K hK)

/-- H2: the automorphism cardinality for a module whose type sequence is
`muPrimeW e w`. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) [Finite (H3Pair.DVRQuot π 1)]
    [Fintype (IsLocalRing.ResidueField R)]
    {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (w : Fin (H3Final.h3LevelMax e) → ℕ)
    (hw : ∀ i, w i ≤ H3Final.h3LayerMult e i)
    (N : Type) [AddCommGroup N] [Module R N] [Finite N]
    (hN : ∀ t : ℕ,
      H3Class.typeSeq π N t =
        if h : t < H3Final.h3LevelMax e then
          H3Final.muPrimeW e w ⟨t, h⟩
        else 0),
    Nat.card (N ≃ₗ[R] N) =
      H3Final.autFactor (F := IsLocalRing.ResidueField R) e w

/-- H3: the abstract fiberwise factorization of the final sum `Nw`. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F]
    {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    {AdK AdI : Type} [Fintype AdK] [Fintype AdI]
    (wK : AdK → Fin (H3Final.h3LevelMax e) → ℕ)
    (wI : AdI → Fin (H3Final.h3LevelMax e) → ℕ)
    (ell : AdK → ℕ) (aut : AdI → ℕ)
    (hKbox : ∀ K, wK K ∈ Fintype.piFinset (fun i : Fin (H3Final.h3LevelMax e) =>
      Finset.range (H3Final.h3LayerMult e i + 1)))
    (hIbox : ∀ I, wI I ∈ Fintype.piFinset (fun i : Fin (H3Final.h3LevelMax e) =>
      Finset.range (H3Final.h3LayerMult e i + 1)))
    (hell : ∀ K, ell K = H3Final.ellW e (wK K))
    (hKcard : ∀ w ∈ Fintype.piFinset (fun i : Fin (H3Final.h3LevelMax e) =>
        Finset.range (H3Final.h3LayerMult e i + 1)),
      Nat.card {K : AdK // wK K = w} =
        H3Hall.hallSubmoduleTerm (F := F) (H3Final.h3LayerMult e)
          (fun i => H3Final.h3LayerMult e i - w i))
    (hIcard : ∀ w ∈ Fintype.piFinset (fun i : Fin (H3Final.h3LevelMax e) =>
        Finset.range (H3Final.h3LayerMult e i + 1)),
      Nat.card {I : AdI // wI I = w} =
        H3Hall.hallQuotientTerm (F := F) (H3Final.h3LayerMult e) w)
    (haut : ∀ I, aut I = H3Final.autFactor (F := F) e (wI I)),
    (∑ K : AdK, ∑ I : AdI,
        (Nat.card F) ^ (ell K * ell K) *
          (if wK K = wI I then aut I else 0)) =
      H3Final.Nw (F := F) e

/-- `muPrimeW` is injective in the increment sequence. -/
lemma muPrimeW_inj {k : ℕ} (e : Fin k → ℕ) :
    Function.Injective
      (fun w : Fin (H3Final.h3LevelMax e) → ℕ => H3Final.muPrimeW e w) := by
  intro w1 w2 h
  funext i
  have hi := congrFun h i
  unfold H3Final.muPrimeW at hi
  exact Nat.add_left_cancel hi

/-- The increment of the flag-dimension of an admissible range submodule is at
most the multiplicity of the corresponding layer. -/
lemma rVal_step_le {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (I : Submodule R (H3Class.CyclicProd π e))
    (i : Fin (H3Final.h3LevelMax e)) :
    H3IFormula.rVal π hπ e he I ((i : ℕ) + 1) -
        H3IFormula.rVal π hπ e he I (i : ℕ) ≤
      H3Final.h3LayerMult e i := by
  classical
  let F := IsLocalRing.ResidueField R
  let W := H3IFormula.Wsub π hπ e he I
  let A := W ⊓ H3IFormula.levelSub (R := R) e ((i : ℕ) + 1)
  let B := H3IFormula.levelSub (R := R) e (i : ℕ)
  have hmono : H3IFormula.levelSub (R := R) e (i : ℕ) ≤
      H3IFormula.levelSub (R := R) e ((i : ℕ) + 1) :=
    H3IFormula.levelSub_mono (Nat.le_succ (i : ℕ))
  have hinf : A ⊓ B = W ⊓ H3IFormula.levelSub (R := R) e (i : ℕ) := by
    dsimp [A, B]
    rw [inf_assoc, inf_eq_right.mpr hmono]
  have hsup : A ⊔ B ≤ H3IFormula.levelSub (R := R) e ((i : ℕ) + 1) := by
    apply sup_le
    · exact inf_le_right
    · exact hmono
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K := F) A B
  have hsupdim : Module.finrank F ↥(A ⊔ B) ≤
      Module.finrank F ↥(H3IFormula.levelSub (R := R) e ((i : ℕ) + 1)) :=
    Submodule.finrank_mono (R := F) hsup
  rw [H3IFormula.finrank_levelSub π hπ e ((i : ℕ) + 1)] at hsupdim
  have hinfdim : Module.finrank F ↥(A ⊓ B) =
      H3IFormula.rVal π hπ e he I (i : ℕ) := by
    rw [hinf]
    rfl
  have hBdim : Module.finrank F ↥B =
      (Finset.univ.filter (fun j : Fin k => e j ≤ (i : ℕ))).card :=
    H3IFormula.finrank_levelSub π hπ e (i : ℕ)
  have hAdim : Module.finrank F ↥A =
      H3IFormula.rVal π hπ e he I ((i : ℕ) + 1) := rfl
  rw [hinfdim, hBdim, hAdim] at hdim
  have hcard := H3LeadI.card_filter_le_succ_eq e (i : ℕ)
  have hlayer := H3LeadI.h3LayerMult_eq_filter_card e i
  omega

/-- Pair-set identity on a cyclic product, deduced from H1, H2, H3. -/
theorem card_pairSet_cyclicProd_eq_Nw
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π)
    [Finite (H3Pair.DVRQuot π 1)] [Fintype (IsLocalRing.ResidueField R)]
    {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (h1 : H1) (h2 : H2) (h3 : H3) :
    Nat.card (H3Pair.PairSet π (H3Class.CyclicProd π e)) =
      H3Final.Nw (F := IsLocalRing.ResidueField R) e := by
  classical
  let F := IsLocalRing.ResidueField R
  let L := H3Final.h3LevelMax e
  let m := H3Final.h3LayerMult e
  let M := H3Class.CyclicProd π e
  haveI hfinM : Finite M := by
    dsimp only [M, H3Class.CyclicProd, H3Class.DVRQuot, H3Aut.CyclicProd, H3Aut.DVRQuot]
    exact H3Aut.finite_cyclicProd π hπ e
  haveI hmodM : Module.Finite R M := Module.Finite.of_finite
  haveI : Fintype (Submodule R M) := Fintype.ofFinite _
  let AdK := {K : Submodule R M // H3Pair.IsAdmissibleKernel π K}
  let AdI := {I : Submodule R M // H3Pair.IsAdmissibleRange π I}
  haveI : Fintype AdK := Fintype.ofFinite _
  haveI : Fintype AdI := Fintype.ofFinite _
  ---- Destructure H1 at the relevant data.
  have hk1 := h1 R π hπ e he
  rcases hk1 with ⟨h1card, h1box, h1type, h1ell⟩
  ---- K-side functions.
  let wKf : AdK → Fin L → ℕ := fun K => wK π e K.1
  let wIf : AdI → Fin L → ℕ := fun I i =>
    H3IFormula.rVal π hπ e he I.1 ((i : ℕ) + 1) -
      H3IFormula.rVal π hπ e he I.1 (i : ℕ)
  let ell : AdK → ℕ := fun K => H3Pair.kernelDim π hπ K.1 K.2
  let aut : AdI → ℕ := fun I => Nat.card (↥I.1 ≃ₗ[R] ↥I.1)
  ---- Box memberships.
  have hKbox : ∀ K, wKf K ∈ Fintype.piFinset (fun i : Fin L =>
      Finset.range (m i + 1)) := by
    intro K
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hb := h1box K.1 K.2 i
    dsimp only [wKf, wK, m]
    omega
  have hIbox : ∀ I, wIf I ∈ Fintype.piFinset (fun i : Fin L =>
      Finset.range (m i + 1)) := by
    intro I
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hb := rVal_step_le π hπ e he I.1 i
    dsimp [wIf, m]
    omega
  ---- Helper: membership in the box gives pointwise bounds.
  have box_le : ∀ {w : Fin L → ℕ},
      w ∈ Fintype.piFinset (fun i : Fin L => Finset.range (m i + 1)) →
      ∀ i, w i ≤ m i := by
    intro w hw i
    rw [Fintype.mem_piFinset] at hw
    have hi := hw i
    rw [Finset.mem_range] at hi
    omega
  ---- K-side cardinalities.
  have hKcard : ∀ w ∈ Fintype.piFinset (fun i : Fin L =>
      Finset.range (m i + 1)),
      Nat.card {K : AdK // wKf K = w} =
        H3Hall.hallSubmoduleTerm (F := F) m
          (fun i => m i - w i) := by
    intro w hw
    have hw' : ∀ i, w i ≤ m i := box_le hw
    calc
      Nat.card {K : AdK // wKf K = w}
          = Nat.card {K : AdK // ∀ i : Fin L,
              m i - (H3KFormula.flagDim π e K.1 i -
                H3KFormula.flagDim π e K.1 ((i : ℕ) + 1)) = w i} := by
            apply Nat.card_congr
            exact Equiv.subtypeEquivRight (fun K => by
              dsimp only [wKf, L, m]
              exact funext_iff)
      _ = H3Hall.hallSubmoduleTerm (F := F) m
            (fun i => m i - w i) := h1card w hw'
  ---- I-side cardinalities.
  have hIcard : ∀ w ∈ Fintype.piFinset (fun i : Fin L =>
      Finset.range (m i + 1)),
      Nat.card {I : AdI // wIf I = w} =
        H3Hall.hallQuotientTerm (F := F) m w := by
    intro w hw
    calc
      Nat.card {I : AdI // wIf I = w}
          = Nat.card {I : AdI // ∀ i : Fin L,
              H3IFormula.rVal π hπ e he I.1 ((i : ℕ) + 1) -
                H3IFormula.rVal π hπ e he I.1 (i : ℕ) = w i} := by
            apply Nat.card_congr
            exact Equiv.subtypeEquivRight (fun I => by
              dsimp only [wIf, L, m]
              exact funext_iff)
      _ = H3Hall.hallQuotientTerm (F := F) m w :=
            H3LeadI.card_admissibleRange_wI_eq π hπ e he w
  ---- Kernel dimensions.
  have hell : ∀ K : AdK, ell K = H3Final.ellW e (wKf K) := by
    intro K
    have h := h1ell K.1 K.2
    dsimp [ell, wKf, wK] at h ⊢
    exact h.symm
  ---- Automorphism factors.
  have haut : ∀ I : AdI, aut I =
      H3Final.autFactor (F := F) e (wIf I) := by
    intro I
    have hwI : ∀ i, wIf I i ≤ m i := box_le (hIbox I)
    have hN : ∀ t : ℕ, H3Class.typeSeq π ↥I.1 t =
        if h : t < H3Final.h3LevelMax e then
          H3Final.muPrimeW e (wIf I) ⟨t, h⟩ else 0 := by
      apply (H3LeadIExtra.rVal_increments_iff_typeSeq π hπ e he I.1 I.2 (wIf I)).mp
      intro i
      rfl
    exact h2 R π hπ e he (wIf I) hwI ↥I.1 hN
  ---- Rewrite the inner fiber cardinality.
  have hinner : ∀ (K : AdK) (I : AdI),
      Nat.card {X : Module.End R M //
          LinearMap.ker X = K.1 ∧ LinearMap.range X = I.1} =
        if wKf K = wIf I then aut I else 0 := by
    intro K I
    have hKseq : ∀ s : ℕ, H3Class.typeSeq π (M ⧸ K.1) s =
        if h : s < H3Final.h3LevelMax e then
          H3Final.muPrimeW e (wKf K) ⟨s, h⟩ else 0 := by
      intro s
      have h := h1type K.1 K.2 s
      exact h
    have hIseq : ∀ s : ℕ, H3Class.typeSeq π ↥I.1 s =
        if h : s < H3Final.h3LevelMax e then
          H3Final.muPrimeW e (wIf I) ⟨s, h⟩ else 0 := by
      apply (H3LeadIExtra.rVal_increments_iff_typeSeq π hπ e he I.1 I.2 (wIf I)).mp
      intro i
      rfl
    by_cases hcond : wKf K = wIf I
    · rw [if_pos hcond]
      have hseq : ∀ s : ℕ, H3Class.typeSeq π (M ⧸ K.1) s =
          H3Class.typeSeq π ↥I.1 s := by
        intro s
        rw [hKseq s, hIseq s]
        by_cases hs : s < H3Final.h3LevelMax e
        · rw [dif_pos hs, dif_pos hs, hcond]
        · rw [dif_neg hs, dif_neg hs]
      have hnon : Nonempty ((M ⧸ K.1) ≃ₗ[R] ↥I.1) :=
        (H3Class.quotient_equiv_iff_typeSeq_eq π hπ M K.1 ↥I.1).mpr hseq
      exact H3Pair.card_endo_ker_range_iso π K.1 I.1 K.2 I.2 hnon
    · rw [if_neg hcond]
      have hzero := H3Pair.card_endo_ker_range_eq_zero_of_not_nonempty π K.1 I.1
        (by
          intro hnon
          apply hcond
          have hseq : ∀ s : ℕ, H3Class.typeSeq π (M ⧸ K.1) s = H3Class.typeSeq π ↥I.1 s :=
            (H3Class.quotient_equiv_iff_typeSeq_eq π hπ M K.1 ↥I.1).mp hnon
          apply muPrimeW_inj e
          funext i
          have hKs := hKseq (i : ℕ)
          have hIs := hIseq (i : ℕ)
          have hts := hseq (i : ℕ)
          rw [hKs, hIs] at hts
          simpa [i.isLt] using hts)
      exact hzero
  ---- Assemble condSumKI into the H3 abstract sum.
  have hSumEq :
      H3Pair.condSumKI (M := M) π hπ =
        ∑ K : AdK, ∑ I : AdI,
          (Nat.card F) ^ (ell K * ell K) * (if wKf K = wIf I then aut I else 0) := by
    unfold H3Pair.condSumKI
    have hq : Nat.card (H3Pair.DVRQuot π 1) = Nat.card F := by
      dsimp [F]
      exact H3Field.card_quot_span_eq_residueField π hπ
    apply Finset.sum_congr
    · ext x; simp
    · intro K _
      apply Finset.sum_congr
      · ext x; simp
      · intro I _
        rw [hinner K I, hq]
  have hNw : (∑ K : AdK, ∑ I : AdI,
          (Nat.card F) ^ (ell K * ell K) * (if wKf K = wIf I then aut I else 0)) =
      H3Final.Nw (F := F) e := by
    exact h3 F e he wKf wIf ell aut hKbox hIbox hell hKcard hIcard haut
  rw [H3Pair.card_pairSet_eq_condSumKI (M := M) π hπ, hSumEq, hNw]

end OMA.R_mo_487945_R1_H3_R1

namespace OMA

open OMA.S_mo_487945

/-- Reduction of the cross-ring independence statement to the three
hypotheses `H1`, `H2`, `H3`. -/
theorem solution_of_formula
    (hformula : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      (π : R), Irreducible π →
      ∀ [Fintype (IsLocalRing.ResidueField R)] {n : ℕ} (partition : n.Partition),
        endomorphismPairCount π partition =
          H3Final.Nw (F := IsLocalRing.ResidueField R) (H3Model.partitionLam partition)) :
    OMA.R_mo_487945_R1.H3 := by
  classical
  intro q hq n partition R S instRc instRd instRv instSc instSd instSv hR hS
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨ρ₀, hρ₀⟩ := IsDiscreteValuationRing.exists_irreducible S
  refine ⟨π₀, ρ₀, hπ₀, hρ₀, ?_⟩
  have hq0 : q ≠ 0 := IsPrimePow.ne_zero hq
  haveI : Finite (IsLocalRing.ResidueField R) :=
    Nat.finite_of_card_ne_zero (by rw [hR]; exact hq0)
  haveI : Finite (IsLocalRing.ResidueField S) :=
    Nat.finite_of_card_ne_zero (by rw [hS]; exact hq0)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  letI : Fintype (IsLocalRing.ResidueField S) := Fintype.ofFinite _
  rw [hformula R π₀ hπ₀ (n := n) partition,
    hformula S ρ₀ hρ₀ (n := n) partition]
  exact H3Final.Nw_eq_of_card_eq
    (F := IsLocalRing.ResidueField R) (K := IsLocalRing.ResidueField S)
    (by rw [hR, hS]) (H3Model.partitionLam partition)

theorem solution_of_hypotheses
    (h1 : OMA.R_mo_487945_R1_H3_R1.H1)
    (h2 : OMA.R_mo_487945_R1_H3_R1.H2)
    (h3 : OMA.R_mo_487945_R1_H3_R1.H3) :
    OMA.R_mo_487945_R1.H3 := by
  classical
  apply solution_of_formula
  intro R instRc instRd instRv π hπ instF n partition
  let F := IsLocalRing.ResidueField R
  have hcardQ := H3Field.card_quot_span_eq_residueField π hπ
  have hpos : 0 < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨0⟩
  have hQne : Nat.card (H3Class.DVRQuot π 1) ≠ 0 := by
    rw [hcardQ]
    exact Nat.ne_of_gt hpos
  haveI : Finite (H3Class.DVRQuot π 1) :=
    Nat.finite_of_card_ne_zero hQne
  let e := H3Model.partitionLam partition
  have he : ∀ i, 1 ≤ e i := H3Model.partitionLam_pos partition
  have hpair := OMA.R_mo_487945_R1_H3_R1.card_pairSet_cyclicProd_eq_Nw π hπ e he h1 h2 h3
  have hPart : endomorphismPairCount π partition =
      Nat.card (H3Pair.PairSet π (H3Class.CyclicProd π e)) := by
    dsimp [e, H3Model.partitionLam, H3Class.CyclicProd, endomorphismPairCount,
      H3Pair.PairSet, H3Model.partitionModule]
    rfl
  rw [← hpair]
  exact hPart.symm

end OMA

namespace OMA.R_mo_487945_R1_H3_R1

/-- Main reduction theorem. -/
theorem main : H1 → H2 → H3 → OMA.R_mo_487945_R1.H3 := by
  intro h1 h2 h3
  exact OMA.solution_of_hypotheses h1 h2 h3

end OMA.R_mo_487945_R1_H3_R1
