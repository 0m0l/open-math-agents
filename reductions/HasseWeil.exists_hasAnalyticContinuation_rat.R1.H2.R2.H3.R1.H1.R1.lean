import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1
-- Credit: @drdedge

/-!
# Non-semistable modularity from character systems

An operator that vanishes on first Fourier coefficients vanishes at every
prime-to-level index, by the good Hecke relations and stability. If no
integral form passes a fixed family of equations with nonzero first
coefficient, clearing denominators gives an integer combination of the
defect operators acting like multiplication by a positive integer. Applying
a residual Hecke character at a larger prime contradicts this relation.
-/
namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1
/-
# Integral separation by residue characters

Finite integral linear equations that have a non-vanishing first coefficient
modulo arbitrarily large primes admit an exact integral witness. Only linear
functionals on the space of equations are needed, rather than mod ℓ vectors.
-/

namespace PacketLift
noncomputable section
open scoped Classical

variable {V : Type} [AddCommGroup V] {ι : Type} [Fintype ι]

/-- Clear denominators after extending the functional on the image of the defects. -/
theorem integral_relation (d : V →ₗ[ℤ] (ι → ℤ)) (e : V →ₗ[ℤ] ℤ)
    (h : ∀ x, d x = 0 → e x = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : ι → ℤ, ∀ x, (m : ℤ) * e x = ∑ i, c i * d x i := by
  let : Module ℤ (V ⧸ d.ker) := Submodule.Quotient.module d.ker
  let dr : (V ⧸ d.ker) →ₗ[ℤ] (ι → ℤ) := d.ker.liftQ d le_rfl
  have hinj : Function.Injective dr := by
    apply (LinearMap.ker_eq_bot).mp
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  let er := (Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp e
  have he : d.ker ≤ er.ker := by
    intro x hx
    change d x = 0 at hx
    change (e x : ℚ) = 0
    simp [h x hx]
  obtain ⟨a, ha⟩ := (Module.Baer.of_divisible ℚ).extension_property dr hinj
    (d.ker.liftQ er he)
  have hf (x : V) : a (d x) = (e x : ℚ) :=
    DFunLike.congr_fun ha (Submodule.Quotient.mk x)
  let t : ι → ℚ := fun i => a (Pi.single i 1)
  let m := ∏ i, (t i).den
  have hm : 0 < m := Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (t i).den_nz)
  have hc (i : ι) : ∃ c : ℤ, (c : ℚ) = (m : ℚ) * t i := by
    have hdiv : (t i).den ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨k,hk⟩ := hdiv
    refine ⟨(k : ℤ) * (t i).num, ?_⟩
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm _ (k : ℚ),
      mul_assoc, Rat.den_mul_eq_num]
  choose c hc using hc
  refine ⟨m, hm, c, ?_⟩
  intro x
  have sum : (∑ i, d x i • (Pi.single i 1 : ι → ℤ)) = d x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hexp : (e x : ℚ) = ∑ i, ((d x i : ℤ) : ℚ) * t i := by
    calc
      _ = a (d x) := (hf x).symm
      _ = a (∑ i, d x i • (Pi.single i 1 : ι → ℤ)) := congrArg a sum.symm
      _ = _ := by simp only [map_sum, map_zsmul, t]; simp only [zsmul_eq_mul]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul,Int.cast_natCast,hexp,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul,hc]
  ring

/-- A residue character need only annihilate the kernel of the first-coefficient
pairing. There is no freeness, finite-generation or integral-basis hypothesis. -/
theorem separate {A : Type} [Ring A] (eval : A →ₗ[ℤ] (V →ₗ[ℤ] ℤ)) (r : ι → A)
    (h : ∀ b : ℕ, ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ ∃ χ : A →+* ZMod ℓ,
      (∀ a, eval a = 0 → χ a = 0) ∧ ∀ i, χ (r i) = 0) :
    ∃ x : V, eval 1 x ≠ 0 ∧ ∀ i, eval (r i) x = 0 := by
  let d := LinearMap.pi (fun i => eval (r i))
  by_contra hn
  have hf (x : V) (hx : d x = 0) : eval 1 x = 0 := by
    by_contra h'
    exact hn ⟨x, h', fun i => congrFun hx i⟩
  obtain ⟨m, hm, c, hc⟩ := integral_relation d (eval 1) hf
  obtain ⟨ℓ, hb, _, χ, hχ, hr⟩ := h m
  have hz : eval ((m : A) - ∑ i, c i • r i) = 0 := by
    have hm' : (m : A) = m • (1 : A) := by simp
    rw [hm', map_sub, map_nsmul, map_sum, sub_eq_zero]
    ext x
    simp only [map_zsmul, LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [nsmul_eq_mul, zsmul_eq_mul]
    exact hc x
  have hzero := hχ _ hz
  have hcast : (m : ZMod ℓ) = 0 := by
    simpa only [map_sub, map_natCast, map_sum, map_zsmul, hr, smul_zero,
      Finset.sum_const_zero, sub_zero] using hzero
  have hdiv : ℓ ∣ m := by
    have : (ℓ : ℤ) ∣ (m : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      simpa only [Int.cast_natCast] using hcast)
    exact_mod_cast this
  exact (not_le.mpr hb) (Nat.le_of_dvd hm hdiv)

end
end PacketLift

open scoped Classical
open UpperHalfPlane
/-- Stability under good-prime Hecke operators at arbitrary positive level. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 g).coeff n =
      (UpperHalfPlane.qExpansion 1 f).coeff (p*n) +
      if p ∣ n then (p : ℂ) * (UpperHalfPlane.qExpansion 1 f).coeff (n/p) else 0

/-- At a fixed level for the curve, arbitrarily large residue characteristics
admit a good-prime Hecke character matching the prescribed traces through
any fixed bound. The first condition makes it a character of the image
on integral modular profiles at indices coprime to the level. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (¬ ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∀ T : ℕ → Module.End ℤ (ℕ → ℤ),
    (∀ p : ℕ, ∀ a : ℕ → ℤ, ∀ n : ℕ,
      T p a n = a (p*n) + if p ∣ n then (p : ℤ)*a (n/p) else 0) →
    ∃ N : ℕ, 0 < N ∧
      ∀ bound b : ℕ,
        let P := {p : ℕ // p.Prime ∧ ¬ p ∣ N ∧ p ≤ bound}
        let R := Algebra.adjoin ℤ (Set.range fun p : P => T p)
        ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ ∃ χ : R →+* ZMod ℓ,
        (∀ a : R, (∀ x : ℕ → ℤ,
          (∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
            ∀ n, (qExpansion 1 f).coeff n = (x n : ℂ)) →
          ∀ n : ℕ, 0 < n → n.Coprime N → a.val x n = 0) → χ a = 0) ∧
        ∀ p : P,
          χ ⟨T p, Algebra.subset_adjoin ⟨p,rfl⟩⟩ = (E.LFunction p.val : ZMod ℓ)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1.H1 := by
  intro h₁ h₂ A B hab E hn
  let T (p : ℕ) : Module.End ℤ (ℕ → ℤ) := {
    toFun a n := a (p*n) + if p ∣ n then (p : ℤ)*a (n/p) else 0
    map_add' := by
      intro a b
      ext n
      simp only [Pi.add_apply]
      split <;> ring
    map_smul' := by
      intro c a
      ext n
      simp only [Pi.smul_apply, RingHom.id_apply, zsmul_eq_mul]
      split <;> ring }
  have act (p : ℕ) (a : (ℕ → ℤ)) (n : ℕ) :
      T p a n = a (p*n) + if p ∣ n then (p : ℤ)*a (n/p) else 0 := rfl

  obtain ⟨N,hN,hχ⟩ := h₂ A B hab hn T act
  let : NeZero N := ⟨hN.ne'⟩
  let Gamma (N : ℕ) := ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
  let P := fun b : ℕ => {p : ℕ // p.Prime ∧ ¬ p ∣ N ∧ p ≤ b}
  let R := fun b : ℕ => Algebra.adjoin ℤ (Set.range fun p : P b => T p)
  let gen {b : ℕ} (p : P b) : R b := ⟨T p, Algebra.subset_adjoin ⟨p,rfl⟩⟩
  have T_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : Commute (T p) (T q) := by
    by_cases h : p = q
    · rw [h]
    have pq : ¬ p ∣ q := mt (Nat.prime_dvd_prime_iff_eq hp hq).mp h
    have qp : ¬ q ∣ p := mt (Nat.prime_dvd_prime_iff_eq hq hp).mp (Ne.symm h)
    have key {p q : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (n : ℕ) :
        p ∣ q*n ↔ p ∣ n := by simp [hp.dvd_mul, hpq]
    have div {p q n : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (hn : q ∣ n) :
        p ∣ n/q ↔ p ∣ n := by
      conv => rhs; rw [← Nat.mul_div_cancel' hn]
      exact (key hp hpq _).symm
    show T p * T q = T q * T p
    ext a n
    simp only [Module.End.mul_apply, act, key hp pq, key hq qp, Nat.mul_left_comm q p]
    by_cases hn : p ∣ n
    · simp only [if_pos hn, Nat.mul_div_assoc q hn]
      by_cases hm : q ∣ n
      · simp only [if_pos hm, Nat.mul_div_assoc p hm, if_pos ((div hq qp hn).mpr hm),
          if_pos ((div hp pq hm).mpr hn), Nat.div_div_eq_div_mul, Nat.mul_comm q p]
        ring
      · simp only [if_neg hm, if_neg (mt (div hq qp hn).mp hm)]
        ring
    · simp only [if_neg hn]
      by_cases hm : q ∣ n
      · simp only [if_pos hm, Nat.mul_div_assoc p hm, if_neg (mt (div hp pq hm).mp hn)]
        ring
      · simp only [if_neg hm]

  have comm_gen {b d : ℕ} (u : R b) (p : P d) :
      Commute (u.val : Module.End ℤ (ℕ → ℤ)) (T p) := by
    refine Algebra.adjoin_induction (p := fun x _ => Commute x (T p)) ?_ ?_ ?_ ?_ u.property
    · rintro _ ⟨q,rfl⟩
      exact T_comm q.property.1 p.property.1
    · exact fun m => Algebra.commutes _ _
    · exact fun _ _ _ _ h k => h.add_left k
    · exact fun _ _ _ _ h k => h.mul_left k

  /- Every prime-to-level coefficient occurs as the first coefficient of a Hecke translate. -/
  have coefficient {n b : ℕ} (hn : 0 < n) (hN : n.Coprime N) (hnb : n ≤ b) :
      ∃ u : R b, ∀ x : (ℕ → ℤ), u.val x 1 = x n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n = 1
      · exact ⟨1,fun x => congrArg x h.symm⟩
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
      let prime : P b := ⟨p, hp, hp.coprime_iff_not_dvd.mp (hN.of_dvd_left hd),
        le_trans (Nat.le_of_dvd hn hd) hnb⟩
      let m := n / p
      have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      have hlt : m < n := Nat.div_lt_self hn hp.one_lt
      have hmc : m.Coprime N := hN.of_dvd_left (Nat.div_dvd_of_dvd hd)
      have hpm : p*m = n := Nat.mul_div_cancel' hd
      obtain ⟨u,hu⟩ := ih m hlt hm hmc (le_trans hlt.le hnb)
      by_cases hd' : p ∣ m
      · obtain ⟨v,hv⟩ := ih (m/p) (lt_trans (Nat.div_lt_self hm hp.one_lt) hlt)
          (Nat.div_pos (Nat.le_of_dvd hm hd') hp.pos) (hmc.of_dvd_left (Nat.div_dvd_of_dvd hd'))
          (le_trans (Nat.div_le_self _ _) (le_trans hlt.le hnb))
        refine ⟨u * gen prime - p • v, fun x => ?_⟩
        change u.val (T p x) 1 - p • v.val x 1 = _
        rw [hu, hv, act, if_pos hd', hpm, nsmul_eq_mul, add_sub_cancel_right]
      · refine ⟨u * gen prime, fun x => ?_⟩
        change u.val (T p x) 1 = _
        rw [hu, act, if_neg hd', hpm, add_zero]


  let L : Submodule ℤ (ℕ → ℤ) := {
    carrier := {x | ∃ f : CuspForm (Gamma N) 2, ∀ n, (qExpansion 1 f).coeff n = (x n : ℂ)}
    zero_mem' := by
      refine ⟨0, fun n => ?_⟩
      simp [qExpansion_zero]
    add_mem' := by
      have period : (1 : ℝ) ∈ (Gamma N).strictPeriods := by simp [Gamma]
      rintro x y ⟨f,hf⟩ ⟨g,hg⟩
      refine ⟨f+g, fun n => ?_⟩
      change (qExpansion 1 (⇑f + ⇑g)).coeff n = _
      rw [ModularForm.qExpansion_add one_pos period f g]
      simp [hf,hg]
    smul_mem' := by
      have period : (1 : ℝ) ∈ (Gamma N).strictPeriods := by simp [Gamma]
      rintro c x ⟨f,hf⟩
      refine ⟨(c : ℂ) • f, fun n => ?_⟩
      change (qExpansion 1 ((c : ℂ) • ⇑f)).coeff n = _
      rw [ModularForm.qExpansion_smul one_pos period c f]
      simp [hf] }
  have stable :
      ∀ {b : ℕ}, ∀ p : P b, ∀ x ∈ L, T p x ∈ L := by
    rintro _ p x ⟨f,hf⟩
    obtain ⟨g,hg⟩ := h₁ N (NeZero.pos N) p.val p.property.1 p.property.2.1 f
    refine ⟨g,fun n => ?_⟩
    rw [hg,act]
    simp [hf,apply_ite (Int.cast : ℤ → ℂ)]

  let pair (b : ℕ) : R b →ₗ[ℤ] (L →ₗ[ℤ] ℤ) := {
    toFun u := (LinearMap.proj 1).comp (u.val.domRestrict L)
    map_add' := by intro a b; ext; rfl
    map_smul' := by intro a b; ext; rfl }
  have comm_away {b d : ℕ} (v : R b) (u : R d) : Commute (v.val : Module.End ℤ (ℕ → ℤ)) u.val := by
    refine Algebra.adjoin_induction (p := fun x _ => Commute x u.val) ?_ ?_ ?_ ?_ v.property
    · rintro _ ⟨p,rfl⟩
      exact (comm_gen u p).symm
    · exact fun _ => Algebra.commutes _ _
    · exact fun _ _ _ _ h k => h.add_left k
    · exact fun _ _ _ _ h k => h.mul_left k

  have invariant {b : ℕ} (v : R b) :
      ∀ x ∈ L, v.val x ∈ L := by
    refine Algebra.adjoin_induction (p := fun u _ => ∀ x ∈ L, u x ∈ L) ?_ ?_ ?_ ?_ v.property
    · rintro _ ⟨p,rfl⟩
      exact stable p
    · intro m x hx
      exact L.smul_mem m hx
    · exact fun _ _ _ _ h k x hx => L.add_mem (h x hx) (k x hx)
    · exact fun _ _ _ _ h k x hx => h _ (k x hx)

  /- An operator invisible to the first coefficient is zero on all prime-to-level
  coefficients. In particular every residual character of the algebra acting on
  these profiles factors through the pairing with the first Fourier coefficient. -/
  have detects
      {b : ℕ} (u : R b) (h : pair b u = 0)
      (x : (ℕ → ℤ)) (hx : x ∈ L) (n : ℕ) (hn : 0 < n) (hc : n.Coprime N) :
      u.val x n = 0 := by
    obtain ⟨v,hv⟩ := coefficient hn hc (le_refl n)
    rw [← hv (u.val x)]
    have hcomm := congrArg (fun a : Module.End ℤ (ℕ → ℤ) => a x 1) (comm_away v u).eq
    change v.val (u.val x) 1 = u.val (v.val x) 1 at hcomm
    rw [hcomm]
    exact DFunLike.congr_fun h (⟨v.val x, invariant v x hx⟩ : L)


  refine ⟨N,hN,?_⟩
  intro bound b
  let t : ℕ → ℤ := E.LFunction
  let I := { i : Fin (bound+1) × Fin (bound+1) //
    i.1.val.Prime ∧ ¬ i.1.val ∣ N ∧ 0 < i.2.val ∧ i.2.val.Coprime N }
  let p : I → P bound := fun i => ⟨i.val.1.val, i.property.1, i.property.2.1,
    Nat.le_of_lt_succ i.val.1.isLt⟩
  let n : I → ℕ := fun i => i.val.2.val
  have h (i : I) : ∃ u : R bound, ∀ x : (ℕ → ℤ), u.val x 1 = x (n i) :=
    coefficient i.property.2.2.1 i.property.2.2.2 (Nat.le_of_lt_succ i.val.2.isLt)
  choose u hu using h
  let r : I → R bound := fun i =>
    u i * (gen (p i) - (t (p i).val) • (1 : R bound))
  obtain ⟨X,hx,hz⟩ := PacketLift.separate (pair bound) r (by
    intro b
    obtain ⟨ℓ, hb, hp, χ, hχ, ht⟩ := hχ bound b
    refine ⟨ℓ,hb,hp,χ,fun a hpair => hχ a (detects a hpair),?_⟩
    intro i
    dsimp only [r,gen]
    rw [map_mul,map_sub,map_zsmul,map_one,ht (p i),zsmul_eq_mul,mul_one,sub_self,mul_zero])
  let x := X.val
  have h1 : x 1 ≠ 0 := hx
  have ht (q : ℕ) (hq : q.Prime) (hqb : q ≤ bound) (hgood : ¬ q ∣ N)
      (m : ℕ) (hm : 0 < m) (hmb : m ≤ bound) (hcop : m.Coprime N) :
      x (q*m) + (if q ∣ m then (q : ℤ) * x (m/q) else 0) - t q * x m = 0 := by
    let i : I := ⟨(⟨q, Nat.lt_succ_of_le hqb⟩, ⟨m, Nat.lt_succ_of_le hmb⟩), hq, hgood, hm, hcop⟩
    have hi := hz i
    change (u i).val (T q x - (t q) • x) 1 = 0 at hi
    rw [hu,Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul,act] at hi
    exact hi

  obtain ⟨f,hf⟩ : ∃ f : CuspForm (Gamma N) 2, ∀ n, (qExpansion 1 f).coeff n = (x n : ℂ) := X.property
  obtain ⟨ℓ, hℓ, hp⟩ := Nat.exists_infinite_primes (max b (x 1).natAbs + 1)
  have hb : b < ℓ := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_le hℓ)
  refine ⟨ℓ, hb, hp, f, x 1, hf 1, ?_, ?_⟩
  · intro hdiv
    have hd : ℓ ∣ (x 1).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdiv
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h1) hd
    exact (not_le.mpr (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le hℓ))) hle
  · intro p hp' hpb hg n hn hnb hc
    refine ⟨0, ?_⟩
    have eq := congrArg (Int.cast : ℤ → ℂ) (ht p hp' hpb hg n hn hnb hc)
    dsimp only
    simp only [hf, Int.cast_zero, mul_zero]
    simpa only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      apply_ite (Int.cast : ℤ → ℂ)] using eq

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1
