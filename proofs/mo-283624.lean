import OMAStatements.S_mo_283624
import Mathlib

open OMA.S_mo_283624 Matrix
namespace Prism
variable {G k M : Type*} [Group G] [Field k] [AddCommGroup M] [Module k M]
variable {n : ℕ}

def P (z : G) (x : Fin n → G) (i : Fin n) (j : Fin (n+1)) : G :=
  if h : j.val ≤ i.val then x ⟨j.val, by omega⟩
  else z * x ⟨j.val - 1, by omega⟩

def cut (z : G) (x : Fin n → G) (r : ℕ) (j : Fin n) :=
  if j.val < r then x j else z * x j

lemma faces (z : G) (x : Fin n → G) (i : Fin n) :
    P z x i ∘ i.castSucc.succAbove = cut z x i.val ∧
    P z x i ∘ i.succ.succAbove = cut z x (i.val+1) := by
  constructor <;> funext j <;> simp only [Function.comp_apply, Fin.succAbove, cut, P] <;>
    (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]; repeat' split)
  all_goals
    first | rfl | omega

lemma left (z : G) (x : Fin (n+1) → G) (i j : Fin n) (h : j ≤ i) :
    P z x i.succ ∘ j.castSucc.castSucc.succAbove =
    P z (x ∘ j.castSucc.succAbove) i := by
  funext r
  simp only [Function.comp_apply, P, Fin.succAbove]
  (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]; repeat' split)
  all_goals
    first | rfl | omega | (congr 1; first | omega | (congr 1; apply Fin.ext; simp; omega))

lemma right (z : G) (x : Fin (n+1) → G) (i j : Fin n) (h : i ≤ j) :
    P z x i.castSucc ∘ j.succ.succ.succAbove =
    P z (x ∘ j.succ.succAbove) i := by
  funext r
  simp only [Function.comp_apply, P, Fin.succAbove]
  (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]; repeat' split)
  all_goals
    first | rfl | omega | (congr 1; first | omega | (congr 1; apply Fin.ext; simp; omega))

lemma divide (F : Fin (n+1) → M) (j : Fin n) :
    ∑ i, F i = ∑ i : Fin n, ((if i ≤ j then F i.castSucc else 0) +
      (if j ≤ i then F i.succ else 0)) := by
  calc
    _ = ∑ i, ((if i ≤ j.castSucc then F i else 0) +
        (if j.castSucc < i then F i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> first | omega | simp_all
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fin.sum_univ_castSucc,
        Fin.sum_univ_succ (fun i => if j.castSucc < i then F i else 0)]
      simp [Fin.castSucc_lt_succ_iff, not_le.mpr (Fin.castSucc_lt_last j)]

lemma swapSum (F H : Fin (n+1) → Fin n → M)
    (hl : ∀ i j : Fin n, j ≤ i → F i.succ j = H j.castSucc i)
    (hr : ∀ i j : Fin n, i ≤ j → F i.castSucc j = H j.succ i) :
    ∑ i, ∑ j, F i j = ∑ i, ∑ j, H i j := by
  rw [Finset.sum_comm, Finset.sum_comm (f := H)]
  simp_rw [show ∀ j, ∑ i, F i j = _ from fun j => divide (fun i => F i j) j,
    show ∀ j, ∑ i, H i j = _ from fun j => divide (fun i => H i j) j]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm]
  split_ifs <;> simp_all

def skip (i : Fin (n+1)) (j : Fin n) :=
  i.castSucc.succAbove (i.succAbove j)

lemma prism (z : G) (f : (Fin (n+1) → G) → M) (hf : barDiff (k := k) f = 0)
    (x : Fin (n+1) → G) :
    f (fun i => z * x i) - f x =
    ∑ a : Fin (n+1), ∑ b : Fin n, (-1 : k)^a.val •
      ((-1 : k)^b.val • f (P z (x ∘ a.succAbove) b)) := by
  let F (i : Fin (n+1)) (j : Fin n) :=
    -((-1 : k)^i.val • ((-1 : k)^(skip i j).val • f (P z x i ∘ (skip i j).succAbove)))
  let C := fun r => f (cut z x r)
  have row (i : Fin (n+1)) : C i.val - C (i.val+1) = ∑ j, F i j := by
    have e := congrArg (fun y => (-1 : k)^i.val • y) (congrFun hf (P z x i))
    simp only [barDiff, Pi.zero_apply, smul_zero] at e
    rw [Fin.sum_univ_succAbove _ i.castSucc, Fin.sum_univ_succAbove _ i] at e
    have hs : i.castSucc.succAbove i = i.succ := by simp [Fin.succAbove]
    rw [hs, (faces z x i).1, (faces z x i).2, smul_add, smul_add, Fin.val_castSucc,
      Fin.val_succ, pow_succ, smul_smul, smul_smul, ← mul_assoc,
      ← pow_add, ← two_mul, pow_mul] at e
    simp only [neg_sq, one_pow, one_mul, one_smul, neg_smul, Finset.smul_sum] at e
    unfold F skip C
    rw [Finset.sum_neg_distrib]
    apply eq_neg_of_add_eq_zero_left
    simpa only [sub_eq_add_neg, add_assoc] using e
  have tel : ∑ i : Fin (n+1), (C i.val - C (i.val+1)) = C 0 - C (n+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => C i - C (i+1)), ← neg_sub (C (n+1)),
      ← Finset.sum_range_sub C, ← Finset.sum_neg_distrib]
    simp
  have h0 : cut z x 0 = fun i => z * x i := by ext; simp [cut]
  have hn : cut z x (n+1) = x := by funext i; simp [cut, i.isLt]
  unfold C at tel
  rw [h0, hn] at tel
  rw [← tel]
  change ∑ i : Fin (n+1), (C i.val - C (i.val+1)) = _
  simp_rw [row]
  apply swapSum
  · intro i j h
    have hs : skip i.succ j = j.castSucc.castSucc := by
      simp only [skip, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
      split_ifs <;> first | rfl | omega
    unfold F
    rw [hs, left z x i j h]
    simp [pow_succ, smul_smul, mul_comm]
  · intro i j h
    have hs : skip i.castSucc j = j.succ.succ := by
      simp only [skip, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
      split_ifs <;> first | rfl | omega
    unfold F
    rw [hs, right z x i j h]
    simp [pow_succ, smul_smul, mul_comm]

lemma vanish (ρ : G →* (M →ₗ[k] M)) (z : G) (l : k)
    (hz : ∀ g, z * g = g * z) (hl : ∀ m, ρ z m = l • m) (hne : l ≠ 1)
    (q : ℕ) : VanishingCohomology ρ q := by
  have hn := sub_ne_zero.mpr hne
  cases q with
  | zero =>
    intro f he hf
    funext x
    have h := prism z f hf x
    rw [he, hl, show l • f x - f x = (l-1) • f x by rw [sub_smul, one_smul]] at h
    simpa [hn] using h
  | succ q =>
    intro f he hf
    refine ⟨fun x => (l-1)⁻¹ • ∑ i, (-1 : k)^i.val • f (P z x i), ?_, ?_⟩
    · intro g x
      simp only [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : P z (fun j => g * x j) i = fun j => g * P z x i j := by
        funext j
        unfold P
        split <;> simp [← mul_assoc, hz g]
      rw [e, he]
    · funext x
      have h := prism z f hf x
      rw [he, hl, show l • f x - f x = (l-1) • f x by rw [sub_smul, one_smul]] at h
      rw [← inv_smul_smul₀ hn (f x), h, Finset.smul_sum]
      unfold barDiff
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm]
      simp only [Finset.smul_sum]

open MvPolynomial

lemma chooseUnit [Infinite k] (d : ℕ) (hd : 0 < d) :
    ∃ t : kˣ, (t : k)^d ≠ 1 := by
  haveI : NeZero d := ⟨hd.ne'⟩
  by_contra! h
  have hf : Finite kˣ := Finite.of_injective
    (fun t : kˣ => (⟨t, show t^d = 1 by apply Units.ext; simpa using h t⟩ : rootsOfUnity d k))
    (fun _ _ e => congrArg Subtype.val e)
  haveI : Finite k := by
    apply Finite.of_surjective (fun t : Option kˣ => t.elim 0 Units.val)
    intro x
    by_cases hx : x = 0
    · exact ⟨none, hx.symm⟩
    · exact ⟨some (Units.mk0 x hx), rfl⟩
  exact not_finite k

lemma scalePoly (n m d : ℕ) (t : kˣ) (p : homogeneousSubmodule (Fin m × Fin n) k d) :
    tautHomRep n m d (scalarGL n t) p = (t : k)^d • p := by
  apply Subtype.ext
  change tautPolyAction (scalarGL n t) p.val = (t : k)^d • p.val
  rw [p.val.as_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    change s.degree = d
    by_contra h
    exact (mem_support_iff.mp hs) (p.property.coeff_eq_zero h)
  have hx (a : Fin m × Fin n) :
      tautPolyAction (scalarGL n t) (X a) = (t : k) • X a := by
    simp [tautPolyAction, scalarGL, Matrix.one_apply]
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  simp only [map_pow, hx, Algebra.smul_def, algebraMap_eq, mul_pow, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, ← hd]
  simp [tautPolyAction, Finset.prod_pow_eq_pow_sum, mul_left_comm]

variable [CharP k 2]
open Matrix.GeneralLinearGroup

def coc (g : GL (Fin 2) k) : k × k :=
  let A := g.val
  let r : k := ↑((GeneralLinearGroup.det g)⁻¹)
  (r * (A 0 0 * A 0 1), r * (A 1 0 * A 1 1))

lemma coc_mul (g h : GL (Fin 2) k) :
    coc (g*h) = coc g + frobTwistRep k g (coc h) := by
  have aux (a b x y z w r s : k) (hs : s * (x*w-y*z) = 1) :
      r*s*((a*x+b*z)*(a*y+b*w)) =
      r*(a*b)+r*(a^2*(s*(x*y))+b^2*(s*(z*w))) := by
    have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
    linear_combination r*a*b*hs + r*s*a*b*y*z*h2
  have hs : (↑((GeneralLinearGroup.det h)⁻¹) : k) *
      (h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0) = 1 := by
    rw [← det_fin_two, ← GeneralLinearGroup.val_det_apply]
    exact Units.inv_mul (GeneralLinearGroup.det h)
  apply Prod.ext <;>
    simp only [coc, frobTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.fst_add, Prod.snd_add, map_mul, mul_inv, Units.val_mul,
      Matrix.mul_apply, Fin.sum_univ_two] <;> apply aux <;> exact hs

lemma center (t : kˣ) : frobTwistRep k (scalarGL 2 t) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply Prod.ext <;>
    simp [frobTwistRep, scalarGL, GeneralLinearGroup.val_det_apply, det_fin_two,
      Matrix.one_apply, sq, ← mul_assoc]

lemma nonprincipal (t : k) (ht : t ≠ 0) (ht' : t ≠ 1) (v : k × k)
    (h : ∀ g : GL (Fin 2) k, coc g = frobTwistRep k g v - v) : False := by
  let D := GeneralLinearGroup.mkOfDetNeZero !![t, 0; 0, (1 : k)] (by simp [det_fin_two, ht])
  let U := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, (1 : k)] (by simp [det_fin_two])
  have hd := congrArg Prod.snd (h D)
  have hu := congrArg Prod.fst (h U)
  have d : D.val = !![t, 0; 0, 1] := rfl
  have u : U.val = !![1, 1; 0, 1] := rfl
  simp [coc, frobTwistRep, GeneralLinearGroup.val_det_apply, d, u, det_fin_two] at hd hu
  have hv : v.2 = 0 := by
    apply (mul_eq_zero.mp (show (t⁻¹ - 1)*v.2 = 0 by rw [sub_mul, one_mul]; exact hd.symm)).resolve_left
    simpa [sub_eq_zero] using ht'
  simp [hv] at hu

lemma nonvanish (t : k) (ht : t ≠ 0) (ht' : t ≠ 1) :
    ¬ VanishingCohomology (frobTwistRep k) 1 := by
  let f := fun x : Fin 2 → GL (Fin 2) k => coc (x 1) - coc (x 0)
  intro h
  have he : IsEquivariantCochain (frobTwistRep k) f := by
    intro g x
    simp [f, coc_mul, map_sub]
  have hf : barDiff (k := k) f = 0 := by
    funext x
    rw [barDiff, Fin.sum_univ_three]
    change (-1 : k) ^ 0 • (coc (x 2) - coc (x 1)) +
      (-1 : k)^1 • (coc (x 2) - coc (x 0)) +
      (-1 : k)^2 • (coc (x 1) - coc (x 0)) = 0
    simp
  obtain ⟨b, hb, e⟩ := h f he hf
  apply nonprincipal t ht ht' (b (fun _ => 1))
  intro g
  have eg := congrFun e ![1, g]
  have bg := hb g (fun _ => 1)
  have h1 : coc (1 : GL (Fin 2) k) = 0 := by simp [coc]
  simp [barDiff, Fin.sum_univ_two, f, Fin.succAbove, Fin.lt_def, h1, sub_eq_add_neg] at eg
  simp only [mul_one] at bg
  rw [← bg]
  have a : ![(1 : GL (Fin 2) k), g] ∘ Fin.succ = fun _ => g := by
    funext i; fin_cases i; rfl
  have c : ![(1 : GL (Fin 2) k), g] ∘ (1 : Fin 2).succAbove = fun _ => 1 := by
    funext i; fin_cases i; rfl
  simpa only [a, c, sub_eq_add_neg] using eg.symm

end Prism

open Prism

theorem OMA.solution : type_of% @OMA.S_mo_283624.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ k _ M _ _ ρ z l hz hl hn q
    exact vanish ρ z l hz hl hn q
  · intro k _ _ n m
    constructor
    · intro g c
      simp [tautPolyAction]
    · intro d hd q
      obtain ⟨t, ht⟩ := chooseUnit (k := k) d hd
      apply vanish _ (scalarGL n t) ((t : k)^d) _ (scalePoly n m d t) ht q
      intro g
      apply Units.ext
      simp [scalarGL]
  · intro k _ _ h
    obtain ⟨t, ht, ht'⟩ := h
    exact ⟨center, nonvanish t ht ht'⟩
