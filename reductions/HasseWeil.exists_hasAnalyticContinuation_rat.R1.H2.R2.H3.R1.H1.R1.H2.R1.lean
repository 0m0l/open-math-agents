import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1.R1.H2
-- Credit: @drdedge

/-!
# Transport of finite Hecke characters under quadratic twists

Given a common multiple S of the source levels and quadratic moduli,
use level S² for every transported character. Twisting the coefficients
intertwines the good operators up to the corresponding signs. The
integral profiles need only detect the source character at indices
coprime to S. At those indices the twisting factors are units.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1
open UpperHalfPlane
open scoped Classical

/-- Bounded-level character systems up to variable quadratic twist. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (¬ ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∀ T : ℕ → Module.End ℤ (ℕ → ℤ),
    (∀ p : ℕ, ∀ a : ℕ → ℤ, ∀ n : ℕ,
      T p a n = a (p*n) + if p ∣ n then (p : ℤ)*a (n/p) else 0) →
    ∃ S : ℕ, 0 < S ∧ ∀ bound b : ℕ,
      let P := {p : ℕ // p.Prime ∧ ¬ p ∣ S^2 ∧ p ≤ bound}
      let R := Algebra.adjoin ℤ (Set.range fun p : P => T p)
      ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧
      ∃ D m : ℕ, 0 < D ∧ 0 < m ∧ D ∣ S ∧ m ∣ S ∧
      ∃ ψ : MulChar (ZMod m) ℤ, ψ.IsQuadratic ∧ ∃ χ : R →+* ZMod ℓ,
        (∀ a : R, (∀ x : ℕ → ℤ,
          (∃ f : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
            ∀ n, (qExpansion 1 f).coeff n = (x n : ℂ)) →
          ∀ n : ℕ, 0 < n → n.Coprime S → a.val x n = 0) → χ a = 0) ∧
        ∀ p : P,
          χ ⟨T p, Algebra.subset_adjoin ⟨p,rfl⟩⟩ =
            ((ψ (p.val : ZMod m) * E.LFunction p.val : ℤ) : ZMod ℓ)

/-- Quadratic twisting of weight-two forms, including imprimitive characters. -/
def H2 : Prop :=
  ∀ N m L : ℕ, 0 < N → 0 < m → 0 < L → N ∣ L → m^2 ∣ L →
    ∀ ψ : MulChar (ZMod m) ℤ, ψ.IsQuadratic →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∀ n : ℕ, (qExpansion 1 g).coeff n = (ψ (n : ZMod m) : ℂ) * (qExpansion 1 f).coeff n

section

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1.H2 := by
  intro systems twist A B hAB E hn T act
  obtain ⟨S,hS,hs⟩ := systems A B hAB hn T act
  refine ⟨S^2, pow_pos hS 2, ?_⟩
  intro bound b
  let P := {p : ℕ // p.Prime ∧ ¬ p ∣ S^2 ∧ p ≤ bound}
  let R := Algebra.adjoin ℤ (Set.range fun p : P => T p)
  let gen (p : P) : R := ⟨T p, Algebra.subset_adjoin ⟨p,rfl⟩⟩
  obtain ⟨ℓ,hℓ,hp,D,m,hD,hm,hDS,hmS,ψ,hψ,χ,hχ,ht⟩ := hs bound b
  let c := fun n : ℕ => ψ (n : ZMod m)
  let w := fun (x : ℕ → ℤ) (n : ℕ) => c n * x n
  have sqc (n : ℕ) (hn : n.Coprime S) : c n ^ 2 = 1 := by
    have hu : IsUnit (n : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr (hn.of_dvd_right hmS)
    unfold c
    rw [← MulChar.pow_apply' ψ (by decide : (2 : ℕ) ≠ 0), hψ.sq_eq_one, MulChar.one_apply hu]
  have cmul (i j : ℕ) : c (i*j) = c i * c j := by
    unfold c
    rw [Nat.cast_mul, map_mul]
  have prime_sq (p : P) : c p.val ^ 2 = 1 := sqc _ (p.property.1.coprime_iff_not_dvd.mpr
    (fun h => p.property.2.1 (h.trans (dvd_pow_self S (by decide : (2 : ℕ) ≠ 0)))))
  let rel (a b : R) := ∀ x : ℕ → ℤ, a.val (w x) = w (b.val x)
  have genRel (p : P) : rel (gen p) (c p.val • gen p) := by
    intro x
    funext n
    change T p.val (w x) n = c n * (c p.val * T p.val x n)
    rw [act, act]
    simp only [w, cmul]
    split_ifs with hd
    · have he := cmul p.val (n / p.val)
      rw [Nat.mul_div_cancel' hd] at he
      have hn' : c (n / p.val) = c p.val * c n := by
        conv => rhs; rw [he, ← mul_assoc, ← sq, prime_sq, one_mul]
      rw [hn']
      ring
    · ring
  have relAdd {a b c' d : R} (h : rel a b) (k : rel c' d) : rel (a+c') (b+d) := by
    intro x
    change a.val (w x) + c'.val (w x) = w (b.val x + d.val x)
    rw [h x,k x]
    funext n
    simp only [w, Pi.add_apply, mul_add]
  have relMul {a b c' d : R} (h : rel a b) (k : rel c' d) : rel (a*c') (b*d) := by
    intro x
    change a.val (c'.val (w x)) = w (b.val (d.val x))
    rw [k x,h (d.val x)]
  have lift (a : R) : ∃ b : R, rel a b := by
    refine Algebra.adjoin_induction (p := fun x hx => ∃ b : R, rel ⟨x,hx⟩ b) ?_ ?_ ?_ ?_ a.property
    · rintro _ ⟨p,rfl⟩
      exact ⟨_,genRel p⟩
    · intro z
      refine ⟨algebraMap ℤ R z, ?_⟩
      intro x
      funext n
      change z * (c n * x n) = c n * (z * x n)
      ring
    · rintro _ _ _ _ ⟨u,h⟩ ⟨v,k⟩
      exact ⟨u+v,relAdd h k⟩
    · rintro _ _ _ _ ⟨u,h⟩ ⟨v,k⟩
      exact ⟨u*v,relMul h k⟩
  let Gamma := fun L : ℕ => (CongruenceSubgroup.Gamma0 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have kill {a b : R} (h : rel a b)
      (hz : ∀ x : ℕ → ℤ, (∃ f : CuspForm (Gamma (S^2)) 2,
          ∀ n, (qExpansion 1 f).coeff n = (x n : ℂ)) →
          ∀ n : ℕ, 0 < n → n.Coprime (S^2) → a.val x n = 0) : χ b = 0 := by
    apply hχ
    rintro x ⟨f,hf⟩ n hn hcop
    obtain ⟨g,hg⟩ := twist D m (S^2) hD hm (pow_pos hS 2)
      (hDS.trans (dvd_pow_self S (by decide : (2 : ℕ) ≠ 0))) (pow_dvd_pow_of_dvd hmS 2) ψ hψ f
    have e := hz (w x) ⟨g, fun k => by rw [hg,hf]; exact (Int.cast_mul (c k) (x k)).symm⟩ n hn
      (hcop.pow_right 2)
    rw [h x] at e
    have en : c n ≠ 0 := by
      intro hzero
      have u := sqc n hcop
      rw [hzero] at u
      norm_num at u
    exact (mul_eq_zero.mp e).resolve_left en
  have unique {a b d : R} (h : rel a b) (k : rel a d) : χ b = χ d := by
    rw [← sub_eq_zero, ← map_sub]
    refine kill (a := 0) ?_ (fun _ _ _ _ _ => rfl)
    intro x
    change 0 = w (b.val x - d.val x)
    have he := (h x).symm.trans (k x)
    funext n
    exact (by simpa only [w, Pi.sub_apply, mul_sub, Pi.zero_apply] using
      (sub_eq_zero.mpr (congrFun he n)).symm)
  choose pull hpull using lift
  let out : R →+* ZMod ℓ := {
    toFun := fun a => χ (pull a)
    map_one' := (unique (hpull 1) (b := pull 1) (d := 1) (fun _ => rfl)).trans (map_one χ)
    map_mul' := fun a b => (unique (hpull (a*b)) (relMul (hpull a) (hpull b))).trans (map_mul χ _ _)
    map_zero' := (unique (hpull 0) (d := 0) (by intro x; funext n; change 0 = c n * 0; simp)).trans
      (map_zero χ)
    map_add' := fun a b => (unique (hpull (a+b)) (relAdd (hpull a) (hpull b))).trans (map_add χ _ _) }
  refine ⟨ℓ,hℓ,hp,out,fun a => kill (hpull a),?_⟩
  intro p
  change χ (pull (gen p)) = _
  have ht' : χ (gen p) = ((c p.val * E.LFunction p.val : ℤ) : ZMod ℓ) := ht p
  rw [unique (hpull (gen p)) (genRel p), map_zsmul, zsmul_eq_mul, ht', ← Int.cast_mul,
    ← mul_assoc, ← sq, prime_sq p, one_mul]

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1
