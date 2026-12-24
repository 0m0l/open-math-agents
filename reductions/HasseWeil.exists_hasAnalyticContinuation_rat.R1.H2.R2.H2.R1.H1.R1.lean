import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H1.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H1

/-!
# Semistable modularity from finite residual good-prime tests

The lattice of integral defects is saturated at all large primes.
Subtracting a multiple of a second form makes the tests exact.
The test form may vary with the bound and need not be a simultaneous
eigenform. Finite dimension stabilises the descending family of test
spaces. Prime shifts at bad primes preserve the limiting space. A
minimal nonzero invariant subspace then gives simultaneous eigenvectors
without a semisimplicity assumption. The recurrence forces the first
coefficient to be nonzero and gives multiplicativity after normalisation.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1

open UniqueFactorizationMonoid
open scoped Classical

/-- For each fixed bound, weight-two forms with first coefficient nonzero modulo ℓ satisfying the
finite congruences exist at unbounded primes. No integrality or congruences
are required of individual coefficients beyond the stated equalities. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∀ B b : ℕ, ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 (radical W.Δ.natAbs)).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
        ∃ u : ℤ, a 1 = u ∧ ¬ (ℓ : ℤ) ∣ u ∧ ∀ p : ℕ, [Fact p.Prime] → p ≤ B → ¬ (p : ℤ) ∣ W.Δ →
          ∀ n : ℕ, 0 < n → n ≤ B → ∃ z : ℤ,
            a (p * n) - (((p : ℂ) + 1 - Nat.card (W.baseChange (ZMod p)).toAffine.Point) * a n -
              (if p ∣ n then (p : ℂ) * a (n / p) else 0)) = (ℓ : ℂ) * z

/-- Finite dimension of the weight-two cusp coefficient space. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → Squarefree N →
    ∃ V : Submodule ℂ (ℕ → ℂ), FiniteDimensional ℂ V ∧
      (∀ a ∈ V, a 0 = 0) ∧
      ∀ a : ℕ → ℂ, a ∈ V ↔ ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        a = fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n

/-- Stability under U at a level prime. -/
def H3 : Prop :=
  ∀ N : ℕ, 0 < N → Squarefree N → ∀ p : ℕ, p.Prime → p ∣ N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 g).coeff n =
        (UpperHalfPlane.qExpansion 1 f).coeff (p * n)

open scoped nonZeroDivisors

/-- Any fixed integral lattice is saturated at all sufficiently large primes. -/
private lemma eventually_saturated {ι : Type} [Finite ι] (D : Submodule ℤ (ι → ℤ)) :
    ∃ b : ℕ, ∀ ℓ : ℕ, b < ℓ → ℓ.Prime → ∀ z : ι → ℤ, ℓ • z ∈ D → z ∈ D := by
  let Q := (ι → ℤ) ⧸ D
  let T := Submodule.torsion ℤ Q
  let : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  refine ⟨Nat.card T, ?_⟩
  intro ℓ hℓ hp z hz
  have hc : (Nat.card T).Coprime ℓ :=
    (hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr hℓ)
      (Nat.le_of_dvd Nat.card_pos h))).symm
  let x : Q := D.mkQ z
  have hx : ℓ • x = 0 := by
    change ℓ • D.mkQ z = 0
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero D).mpr hz
  have ht : x ∈ T := by
    apply (Submodule.mem_torsion_iff x).mpr
    refine ⟨⟨(ℓ : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)⟩, ?_⟩
    change (ℓ : ℤ) • x = 0
    rwa [Nat.cast_smul_eq_nsmul ℤ]
  have h0 : (⟨x, ht⟩ : T) = 0 := by
    apply hc.nsmul_right_bijective.injective
    change ℓ • (⟨x, ht⟩ : T) = ℓ • (0 : T)
    rw [smul_zero]
    exact Subtype.ext hx
  exact (Submodule.Quotient.mk_eq_zero D).mp (congrArg Subtype.val h0)

/-- Lift a vector with nonzero first coefficient modulo ℓ to the exact kernel.
Only the first coefficient and the defects have to be integral. -/
private lemma exact_of_residual {ι : Type} [Finite ι] (V : Submodule ℂ (ℕ → ℂ))
    (d : (ℕ → ℂ) →ₗ[ℂ] (ι → ℂ))
    (h : ∀ b : ℕ, ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ ∃ a ∈ V, ∃ u : ℤ, a 1 = u ∧ ¬ (ℓ : ℤ) ∣ u ∧
      ∀ i, ∃ z : ℤ, d a i = (ℓ : ℂ) * z) :
    ∃ a ∈ V, a ≠ 0 ∧ d a = 0 := by
  let D : Submodule ℤ (ι → ℤ) := {
    carrier := {z | ∃ a ∈ V, ∃ r : ℤ, a 1 = (r : ℂ) ∧ ∀ i, d a i = (z i : ℂ)}
    zero_mem' := by
      refine ⟨0, V.zero_mem, 0, ?_, ?_⟩ <;> simp
    add_mem' := by
      rintro z w ⟨a, ha, r, ar, da⟩ ⟨c, hc, s, cs, dc⟩
      refine ⟨a + c, V.add_mem ha hc, r + s, ?_, ?_⟩
      · simp [ar, cs]
      · intro i
        simp [da, dc]
    smul_mem' := by
      rintro m z ⟨a, ha, r, ar, da⟩
      refine ⟨(m : ℂ) • a, V.smul_mem _ ha, m*r, ?_, ?_⟩
      · simp [ar]
      · intro i
        simp [da] }
  obtain ⟨b, sat⟩ := eventually_saturated D
  obtain ⟨ℓ, hb, hp, a, ha, u, h1, hu, hd⟩ := h b
  choose z hz using hd
  have hd' : ℓ • z ∈ D := by
    refine ⟨a, ha, u, h1, ?_⟩
    intro i
    simp only [hz, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  obtain ⟨c, hc, r, cr, dc⟩ := sat ℓ hb hp z hd'
  refine ⟨a - (ℓ : ℂ) • c, V.sub_mem ha (V.smul_mem _ hc), ?_, ?_⟩
  · intro hz0
    have e := congrFun hz0 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, cr, Pi.zero_apply,
      sub_eq_zero] at e
    have e' : u = (ℓ : ℤ) * r := by exact_mod_cast e
    exact hu ⟨r, e'⟩

  · ext i
    simp [hz, dc]

private lemma finite_tests (h : H1) (fd : H2) :
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∀ B : ℕ, ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 (radical W.Δ.natAbs)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
      a ≠ 0 ∧ ∀ p : ℕ, [Fact p.Prime] → p ≤ B → ¬ (p : ℤ) ∣ W.Δ →
        ∀ n : ℕ, 0 < n → n ≤ B →
          a (p * n) = ((p : ℂ) + 1 - Nat.card (W.baseChange (ZMod p)).toAffine.Point) * a n -
            (if p ∣ n then (p : ℂ) * a (n / p) else 0) := by
  intro W hΔ hs B
  let N := radical W.Δ.natAbs
  have hN : 0 < N := Nat.pos_of_ne_zero radical_ne_zero
  have hsq : Squarefree N := squarefree_radical
  obtain ⟨V, _, _, image⟩ := fd N hN hsq
  let I := { i : Fin (B+1) × Fin (B+1) //
    i.1.val.Prime ∧ ¬ (i.1.val : ℤ) ∣ W.Δ ∧ 0 < i.2.val }
  let p : I → ℕ := fun i => i.val.1.val
  let n : I → ℕ := fun i => i.val.2.val
  let t := fun i : I =>
    let : Fact (p i).Prime := ⟨i.property.1⟩
    (p i : ℂ) + 1 - Nat.card (W.baseChange (ZMod (p i))).toAffine.Point
  let d : (ℕ → ℂ) →ₗ[ℂ] (I → ℂ) := {
    toFun := fun a i => a (p i * n i) - (t i * a (n i) -
      (if p i ∣ n i then (p i : ℂ) * a (n i / p i) else 0))
    map_add' := by
      intro a c
      ext i
      simp only [Pi.add_apply]
      split <;> ring
    map_smul' := by
      intro x a
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split <;> ring }
  obtain ⟨a, ha, hne, heq⟩ := exact_of_residual V d (by
    intro b
    obtain ⟨ℓ, hl, hp, f, u, h1, hu, hf⟩ := h W hΔ hs B b
    refine ⟨ℓ, hl, hp, _, (image _).mpr ⟨f, rfl⟩, u, h1, hu, ?_⟩
    intro i
    let : Fact (p i).Prime := ⟨i.property.1⟩
    exact hf (p i) (Nat.le_of_lt_succ i.val.1.isLt) i.property.2.1
      (n i) i.property.2.2 (Nat.le_of_lt_succ i.val.2.isLt))
  obtain ⟨f, hf⟩ := (image a).mp ha
  refine ⟨f, ?_⟩
  rw [← hf]
  refine ⟨hne, ?_⟩
  intro q hq hqb hgood m hm hmb
  let i : I := ⟨(⟨q, Nat.lt_succ_of_le hqb⟩, ⟨m, Nat.lt_succ_of_le hmb⟩), hq.out, hgood, hm⟩
  exact sub_eq_zero.mp (congrFun heq i)

private lemma stabilise (V : Submodule ℂ (ℕ → ℂ)) [FiniteDimensional ℂ V]
    (N : ℕ) (t : ℕ → ℂ)
    (tests : ∀ B : ℕ, ∃ a ∈ V, a ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ N →
      ∀ n : ℕ, 0 < n → n ≤ B →
      a (p * n) = t p * a n - (if p ∣ n then (p : ℂ) * a (n / p) else 0)) :
    ∃ U : Submodule ℂ (ℕ → ℂ), U ≠ ⊥ ∧ ∀ a : ℕ → ℂ, a ∈ U ↔
      a ∈ V ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ, 0 < n →
      a (p * n) = t p * a n - (if p ∣ n then (p : ℂ) * a (n / p) else 0) := by
  let F : ℕ → Submodule ℂ (ℕ → ℂ) := fun B => {
    carrier := {a | a ∈ V ∧ ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ N →
      ∀ n : ℕ, 0 < n → n ≤ B →
      a (p * n) = t p * a n - (if p ∣ n then (p : ℂ) * a (n / p) else 0)}
    zero_mem' := by exact ⟨V.zero_mem, by intros; simp⟩
    add_mem' := by
      rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
      refine ⟨V.add_mem ha hb, ?_⟩
      intro p hp hpb hpn n hn hnb
      simp only [Pi.add_apply, ea p hp hpb hpn n hn hnb, eb p hp hpb hpn n hn hnb]
      split <;> ring
    smul_mem' := by
      rintro c a ⟨ha, ea⟩
      refine ⟨V.smul_mem c ha, ?_⟩
      intro p hp hpb hpn n hn hnb
      simp only [Pi.smul_apply, smul_eq_mul, ea p hp hpb hpn n hn hnb]
      split <;> ring }
  have hle : ∀ B, F B ≤ V := fun _ _ h => h.1
  have anti : Antitone F := by
    intro i j hij a ha
    exact ⟨ha.1, fun p hp hpi hpn n hn hni =>
      ha.2 p hp (hpi.trans hij) hpn n hn (hni.trans hij)⟩
  have ex : ∃ d, ∃ B, Module.finrank ℂ (F B) = d := ⟨_, 0, rfl⟩
  obtain ⟨B, hB⟩ := Nat.find_spec ex
  have := Submodule.finiteDimensional_of_le (hle B)
  obtain ⟨a, ha, hne, he⟩ := tests B
  refine ⟨F B, (F B).ne_bot_iff.mpr ⟨a, ⟨ha, he⟩, hne⟩, ?_⟩
  intro b
  constructor
  · intro hb
    refine ⟨hb.1, ?_⟩
    intro p hp hpn n hn
    let C := B + p + n
    have sub := anti (show B ≤ C by unfold C; omega)
    have eq : F C = F B := Submodule.eq_of_le_of_finrank_eq sub
      (le_antisymm (Submodule.finrank_mono sub) (hB ▸ Nat.find_min' ex ⟨C, rfl⟩))
    have hc : b ∈ F C := eq.symm ▸ hb
    exact hc.2 p hp (by unfold C; omega) hpn n hn (by unfold C; omega)
  · exact fun hb => ⟨hb.1, fun p hp _ hpn n hn _ => hb.2 p hp hpn n hn⟩

private lemma simultaneous (U : Submodule ℂ (ℕ → ℂ)) [FiniteDimensional ℂ U]
    (hne : U ≠ ⊥) (N : ℕ)
    (stable : ∀ p : ℕ, p.Prime → p ∣ N → ∀ a ∈ U, (fun n => a (p * n)) ∈ U) :
    ∃ a ∈ U, a ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ N → ∃ c : ℂ, ∀ n : ℕ, a (p*n) = c * a n := by
  let P := fun V : Submodule ℂ (ℕ → ℂ) =>
    V ≤ U ∧ V ≠ ⊥ ∧ ∀ p : ℕ, p.Prime → p ∣ N → ∀ a ∈ V, (fun n => a (p * n)) ∈ V
  have ex : ∃ d, ∃ V : Submodule ℂ (ℕ → ℂ), P V ∧ Module.finrank ℂ V = d :=
    ⟨_, U, ⟨le_rfl, hne, stable⟩, rfl⟩
  obtain ⟨V, ⟨hVU, hV, hst⟩, hd⟩ := Nat.find_spec ex
  have := Submodule.finiteDimensional_of_le hVU
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  obtain ⟨a, ha, hne'⟩ := V.ne_bot_iff.mp hV
  refine ⟨a, hVU ha, hne', ?_⟩
  intro p hp hdvd
  let T : Module.End ℂ V := {
    toFun := fun x => ⟨fun n => x.val (p * n), hst p hp hdvd x.val x.property⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  obtain ⟨c, hc⟩ := T.exists_eigenvalue
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let E : Submodule ℂ (ℕ → ℂ) := {
    carrier := {b | b ∈ V ∧ ∀ n, b (p*n) = c * b n}
    zero_mem' := ⟨V.zero_mem, by simp⟩
    add_mem' := by
      rintro b d ⟨hb, eb⟩ ⟨hd', ed⟩
      exact ⟨V.add_mem hb hd', fun n => by simp only [Pi.add_apply, eb, ed, mul_add]⟩
    smul_mem' := by
      rintro r b ⟨hb, eb⟩
      exact ⟨V.smul_mem r hb, fun n => by simp only [Pi.smul_apply, smul_eq_mul, eb]; ring⟩ }
  have hEV : E ≤ V := fun _ h => h.1
  have hE : P E := by
    refine ⟨hEV.trans hVU, E.ne_bot_iff.mpr ⟨v.val, ⟨v.property, ?_⟩, ?_⟩, ?_⟩
    · exact fun n => congrArg (fun x : V => x.val n) hv.apply_eq_smul
    · exact fun h => hv.2 (Subtype.ext h)
    · intro q hq hqN b hb
      refine ⟨hst q hq hqN b hb.1, ?_⟩
      intro n
      change b (q * (p * n)) = c * b (q * n)
      rw [mul_left_comm q p, hb.2]
  have hmin : Nat.find ex ≤ Module.finrank ℂ E := Nat.find_min' ex ⟨E, hE, rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_eq hEV
    (le_antisymm (Submodule.finrank_mono hEV) (hd.trans_le hmin))
  have haE : a ∈ E := eq.symm ▸ ha
  exact ⟨c, haE.2⟩

private lemma force_one (a t b : ℕ → ℂ) (hzero : a 0 = 0) (hne : a ≠ 0)
    (rec : ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) = t p * a n - (if p ∣ n then b p * a (n / p) else 0)) :
    a 1 ≠ 0 := by
  intro hone
  apply hne
  funext n
  change a n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact hn.symm ▸ hzero
    by_cases h1 : n = 1
    · exact h1.symm ▸ hone
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    have hm := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp.pos
    have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    have e := rec p hp _ hm
    rw [Nat.mul_div_cancel' hd, ih _ hlt, ih _ (lt_of_le_of_lt (Nat.div_le_self _ p) hlt)] at e
    simpa using e

private lemma coprime_mul (a b : ℕ → ℂ) (hzero : a 0 = 0) (hone : a 1 = 1)
    (rec : ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) = a p * a n - (if p ∣ n then b p * a (n / p) else 0)) :
    ∀ m n : ℕ, m.Coprime n → a (m*n) = a m * a n := by
  intro m n
  by_cases hn : n = 0
  · simp [hn, hzero]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hmn
    by_cases hm : m = 0
    · simp [hm, hzero]
    by_cases h1 : m = 1
    · simp [h1, hone]
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    have hne := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hmn)
    have hk := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hp.pos
    have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hp.one_lt
    have hc := Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hd) hmn
    have left := rec p hp _ (Nat.mul_pos hk (Nat.pos_of_ne_zero hn))
    rw [← mul_assoc, Nat.mul_div_cancel' hd, ih _ hlt hc] at left
    have right := rec p hp _ hk
    rw [Nat.mul_div_cancel' hd] at right
    rw [left, right]
    by_cases hd' : p ∣ m / p
    · rw [if_pos (dvd_mul_of_dvd_left hd' n), if_pos hd',
          mul_comm (m / p) n, Nat.mul_div_assoc n hd', mul_comm n,
          ih _ (lt_of_le_of_lt (Nat.div_le_self _ p) hlt)
            (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hd') hc)]
      ring
    · rw [if_neg (mt hp.dvd_mul.mp (not_or.mpr ⟨hd', hne⟩)), if_neg hd']
      ring

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1.H1 := by
  intro residual finite shift W hΔ hs
  have tests := finite_tests residual finite
  let N := radical W.Δ.natAbs
  have hN : 0 < N := Nat.pos_of_ne_zero radical_ne_zero
  have hsq : Squarefree N := squarefree_radical
  have hlevel : ∀ p : ℕ, p.Prime → (p ∣ N ↔ (p : ℤ) ∣ W.Δ) := by
    intro p hp
    rw [Int.natCast_dvd]
    exact dvd_radical_iff_of_irreducible (Nat.prime_iff.mp hp).irreducible
      (Int.natAbs_ne_zero.mpr hΔ)
  refine ⟨N, hN, hsq, hlevel, ?_⟩
  obtain ⟨V, hfin, zero, image⟩ := finite N hN hsq
  let t := fun p : ℕ => if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (p : ℂ) + 1 - Nat.card (W.baseChange (ZMod p)).toAffine.Point else 0
  have trace : ∀ p : ℕ, [Fact p.Prime] →
      t p = (p : ℂ) + 1 - Nat.card (W.baseChange (ZMod p)).toAffine.Point := by
    intro p hp
    exact dif_pos hp.out
  obtain ⟨U, hU, mem⟩ := stabilise V N t (by
    intro B
    obtain ⟨f, hf, he⟩ := tests W hΔ hs B
    refine ⟨_, (image _).mpr ⟨f, rfl⟩, hf, ?_⟩
    intro p hp hpb hpn n hn hnb
    have : Fact p.Prime := ⟨hp⟩
    rw [trace p]
    exact he p hpb (mt (hlevel p hp).mpr hpn) n hn hnb)
  have sub : U ≤ V := fun a ha => ((mem a).mp ha).1
  have := Submodule.finiteDimensional_of_le sub
  obtain ⟨a, ha, hne, eig⟩ := simultaneous U hU N (by
    intro p hp hpN a ha
    apply (mem _).mpr
    obtain ⟨hv, he⟩ := (mem a).mp ha
    constructor
    · obtain ⟨f, hf⟩ := (image a).mp hv
      obtain ⟨g, hg⟩ := shift N hN hsq p hp hpN f
      exact (image _).mpr ⟨g, by subst a; exact funext fun n => (hg n).symm⟩
    intro q hq hqN n hn
    have hqp : ¬ q ∣ p := fun h => hqN (h.trans hpN)
    change a (p * (q * n)) = t q * a (p*n) -
      (if q ∣ n then (q : ℂ) * a (p * (n / q)) else 0)
    rw [mul_left_comm p q, he q hq hqN _ (Nat.mul_pos hp.pos hn)]
    by_cases h : q ∣ n
    · rw [if_pos (dvd_mul_of_dvd_right h p), if_pos h, Nat.mul_div_assoc p h]
    · rw [if_neg (mt hq.dvd_mul.mp (not_or.mpr ⟨hqp, h⟩)), if_neg h])
  let b := fun p : ℕ => if (p : ℤ) ∣ W.Δ then (0 : ℂ) else p
  have all : ∀ p : ℕ, p.Prime → ∃ c : ℂ,
      (¬ p ∣ N → c = t p) ∧ ∀ n : ℕ, 0 < n →
        a (p*n) = c * a n - (if p ∣ n then b p * a (n / p) else 0) := by
    intro p hp
    · by_cases hd : p ∣ N
      · obtain ⟨c, hc⟩ := eig p hp hd
        exact ⟨c, ⟨fun h => False.elim (h hd), fun n _ => by
          simp [hc n, b, (hlevel p hp).mp hd]⟩⟩
      · exact ⟨t p, ⟨fun _ => rfl, fun n hn => by
          simpa only [b, if_neg (mt (hlevel p hp).mpr hd)] using
            ((mem a).mp ha).2 p hp hd n hn⟩⟩

  choose! c hc using all
  have h0 := zero a (sub ha)
  have h1 := force_one a c b h0 hne (fun p hp => (hc p hp).2)
  let x := (a 1)⁻¹ • a
  have x0 : x 0 = 0 := by simp [x, h0]
  have x1 : x 1 = 1 := by simp [x, h1]
  have xr : ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      x (p*n) = c p * x n - (if p ∣ n then b p * x (n / p) else 0) := by
    intro p hp n hn
    simp only [x, Pi.smul_apply, smul_eq_mul, (hc p hp).2 n hn]
    split <;> ring
  have xp : ∀ p : ℕ, p.Prime → x p = c p := by
    intro p hp
    simpa [x1, hp.not_dvd_one] using xr p hp 1 Nat.one_pos
  obtain ⟨f, hf⟩ := (image x).mp (V.smul_mem _ (sub ha))
  refine ⟨f, ?_⟩
  rw [← hf]
  refine ⟨x1, coprime_mul x b x0 x1 (fun p hp => by rw [xp p hp]; exact xr p hp), ?_, ?_⟩
  · intro p hp k
    have e := xr p hp (p ^ (k+1)) (pow_pos hp.pos _)
    rw [if_pos (dvd_pow_self p (Nat.succ_ne_zero k)), pow_succ' p k,
      Nat.mul_div_cancel_left _ hp.pos] at e
    rw [pow_succ' p (k+1), pow_succ' p k, xp p hp]
    exact e
  · intro p hp hd
    exact (xp p hp.out).trans (((hc p hp.out).1 (mt (hlevel p hp.out).mp hd)).trans (trace p))

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1
