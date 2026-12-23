/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @rickyrobinett (upstream commit 31045f89b2aa3b045b1d16600f9e5a4011d633de).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-479788.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_479788
import Mathlib

namespace GrCounter
open Polynomial Matrix
abbrev K := AlgebraicClosure ℚ
abbrev M := Matrix (Fin 2) (Fin 2) K
abbrev A := Fin 3 → M
abbrev P := Polynomial A
abbrev B := Polynomial K
abbrev N := Matrix (Fin 2) (Fin 2) B

lemma mulc0 {T : Type*} [Semiring T] (p q : Polynomial T) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [Polynomial.coeff_mul]
lemma mulc1 {T : Type*} [Semiring T] (p q : Polynomial T) : (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]

def Good (p : P) : Prop := (∀ i, p.coeff 0 i = p.coeff 0 0) ∧
  p.coeff 1 2 = p.coeff 1 0 + p.coeff 1 1

noncomputable def S : Subalgebra K P where
  carrier := {p | Good p}
  zero_mem' := by change Good 0; simp [Good]
  one_mem' := by change Good 1; simp [Good, coeff_one]
  add_mem' := by
    intro p q hp hq
    change Good p at hp
    change Good q at hq
    change Good (p+q)
    simp only [Good, coeff_add, Pi.add_apply]
    exact ⟨fun i => by rw [hp.1 i, hq.1 i], by rw [hp.2, hq.2]; abel⟩
  mul_mem' := by
    intro p q hp hq
    change Good p at hp
    change Good q at hq
    change Good (p*q)
    simp only [Good, mulc0, mulc1, Pi.mul_apply, Pi.add_apply]
    exact ⟨fun i => by rw [hp.1 i, hq.1 i], by
      rw [hp.1 2, hq.1 2, hq.2, hp.2, hp.1 1, hq.1 1]
      simp only [mul_add, add_mul]
      abel⟩
  algebraMap_mem' r := by
    change Good (C (algebraMap K A r))
    simp only [Good, coeff_C_zero, coeff_C_succ, Pi.zero_apply, zero_add, and_true]
    intro i
    rfl

abbrev R := ↥S

noncomputable def G (n : ℕ) : @Submodule K R _ _ Algebra.toModule where
  carrier := {p | ∀ m, m ≠ n → (p : P).coeff m = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy m hm
    change (↑x + ↑y : P).coeff m = _
    rw [coeff_add, hx m hm, hy m hm, add_zero]
  smul_mem' := by
    intro r x hx m hm
    change (r • (x : P)).coeff m = _
    rw [coeff_smul, hx m hm, smul_zero]

lemma mono_good (n : ℕ) (p : R) : Good (monomial n ((p : P).coeff n)) := by
  obtain hp := p.property
  change Good (p : P) at hp
  rcases n with _ | _ | n
  · simpa [Good, coeff_monomial] using hp.1
  · simpa [Good, coeff_monomial] using hp.2
  · simp [Good, coeff_monomial]

noncomputable def mono (n : ℕ) (a : A) (h : Good (monomial n a)) : G n :=
  ⟨⟨monomial n a, h⟩, fun m h => by simp [coeff_monomial, Ne.symm h]⟩
noncomputable def piece (n : ℕ) (p : R) : G n := mono n ((p : P).coeff n) (mono_good n p)

lemma piece_eq (n : ℕ) (p : G n) : monomial n ((p.1 : P).coeff n) = p.1.val := by
  apply Polynomial.ext
  intro m
  by_cases h : m = n
  · subst m; simp
  · rw [p.2 m h]; simp [coeff_monomial, Ne.symm h]

noncomputable def parts (p : R) : DirectSum ℕ (fun i => ↥(G i)) :=
  DFinsupp.mk (p.val.support) (fun i => piece i p)

lemma parts_apply (p : R) (i : ℕ) : parts p i = piece i p := by
  classical
  change DFinsupp.mk (β := fun n => ↥(G n)) p.val.support (fun j => piece j p) i = _
  rw [DFinsupp.mk_apply]
  split
  · rfl
  · rename_i h
    apply Subtype.ext; apply Subtype.ext
    change (0 : P) = monomial i (p.val.coeff i)
    rw [notMem_support_iff.mp h, monomial_zero_right]

noncomputable def partsHom : R →+ DirectSum ℕ (fun i => ↥(G i)) where
  toFun := parts
  map_zero' := by
    apply DirectSum.ext; intro i
    rw [parts_apply, DirectSum.zero_apply]
    apply Subtype.ext; apply Subtype.ext
    change monomial i ((0 : P).coeff i) = 0
    simp
  map_add' p q := by
    apply DirectSum.ext; intro i
    rw [DirectSum.add_apply, parts_apply, parts_apply, parts_apply]
    apply Subtype.ext; apply Subtype.ext
    change monomial i ((p.val+q.val).coeff i) = monomial i (p.val.coeff i) + monomial i (q.val.coeff i)
    rw [coeff_add, map_add]

lemma parts_sum (p : R) : parts p = ∑ i ∈ p.val.support, DirectSum.of (fun n => ↥(G n)) i (piece i p) := by
  classical
  apply DirectSum.ext; intro i
  rw [parts_apply, DirectSum.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji)
  · intro hi
    rw [DirectSum.of_eq_same]
    apply Subtype.ext; apply Subtype.ext
    change monomial i (p.val.coeff i) = 0
    rw [notMem_support_iff.mp hi, monomial_zero_right]

lemma sum_pieces (p : R) : (∑ i ∈ p.val.support, (piece i p).val) = p := by
  apply Subtype.ext
  change S.val (∑ i ∈ p.val.support, (piece i p).val) = p.val
  rw [map_sum]
  exact sum_monomial_eq p.val

noncomputable instance grade : GradedAlgebra G where
  one_mem := by
    intro m hm
    change (1 : P).coeff m = 0
    rw [coeff_one, if_neg hm]
  mul_mem := by
    intro i j x y hx hy m hm
    change (x.val*y.val).coeff m = 0
    rw [← piece_eq i ⟨x,hx⟩, ← piece_eq j ⟨y,hy⟩, monomial_mul_monomial]
    simp [coeff_monomial, Ne.symm hm]
  toDecomposition := DirectSum.Decomposition.ofAddHom G partsHom (by
    ext p : 1
    change DirectSum.coeAddMonoidHom G (parts p) = p
    rw [parts_sum, map_sum]
    simpa only [DirectSum.coeAddMonoidHom_of] using sum_pieces p) (by
    apply DirectSum.addHom_ext
    intro i p
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
    apply DirectSum.ext; intro j
    change parts p.val j = _
    rw [parts_apply]
    by_cases hij : i = j
    · subst j
      rw [DirectSum.of_eq_same]
      apply Subtype.ext; apply Subtype.ext
      exact piece_eq i p
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]
      apply Subtype.ext; apply Subtype.ext
      change monomial j (p.val.val.coeff j) = 0
      rw [p.2 j (Ne.symm hij), monomial_zero_right])

noncomputable def w₀ : A := ![1,0,1]
noncomputable def w₁ : A := ![0,1,1]
noncomputable def t₀ : G 1 := mono 1 w₀ (by simp [Good, w₀, coeff_monomial])
noncomputable def t₁ : G 1 := mono 1 w₁ (by simp [Good, w₁, coeff_monomial])
noncomputable def diag (a : M) : G 0 := mono 0 (fun _ => a) (by simp [Good])

lemma gen : Algebra.adjoin K ((G 0 : Set R) ∪ (G 1 : Set R)) = ⊤ := by
  classical
  let D := Algebra.adjoin K ((G 0 : Set R) ∪ (G 1 : Set R))
  have h0 (x : G 0) : x.val ∈ D := Algebra.subset_adjoin (Or.inl x.property)
  have h1 (x : G 1) : x.val ∈ D := Algebra.subset_adjoin (Or.inr x.property)
  have hm (n : ℕ) (x : G n) : x.val ∈ D := by
    rcases n with _ | _ | n
    · exact h0 x
    · exact h1 x
    let a := x.val.val.coeff (n+2)
    let z := (diag (a 0)).val * t₀.val^(n+2) + (diag (a 1)).val * t₁.val^(n+2) +
      (diag (a 2 - a 0 - a 1)).val * (t₀.val^(n+1) * t₁.val)
    have hz : z ∈ D := D.add_mem (D.add_mem
      (D.mul_mem (h0 _) (D.pow_mem (h1 _) _)) (D.mul_mem (h0 _) (D.pow_mem (h1 _) _)))
      (D.mul_mem (h0 _) (D.mul_mem (D.pow_mem (h1 _) _) (h1 _)))
    have hx : z = x.val := by
      apply Subtype.ext
      change monomial 0 (fun _ => a 0) * (monomial 1 w₀)^(n+2) +
          monomial 0 (fun _ => a 1) * (monomial 1 w₁)^(n+2) +
          monomial 0 (fun _ => a 2 - a 0 - a 1) * ((monomial 1 w₀)^(n+1) * monomial 1 w₁) = x.val.val
      rw [← piece_eq (n+2) x]
      simp only [monomial_pow, monomial_mul_monomial, one_mul, zero_add, ← map_add]
      congr 1
      change _ = a
      funext i
      fin_cases i <;> simp [w₀, w₁, Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
    exact hx ▸ hz
  apply top_unique
  intro p hp
  rw [← sum_pieces p]
  exact D.sum_mem (fun i _ => hm i (piece i p))

noncomputable def out (i : Fin 3) : P →+* N :=
  matPolyEquiv.symm.toRingHom.comp (Polynomial.mapRingHom (Pi.evalRingHom (fun _ : Fin 3 => M) i))

lemma out_coeff (p : P) (i : Fin 3) (n : ℕ) (r s : Fin 2) :
    ((out i p) r s).coeff n = p.coeff n i r s := by
  rw [← matPolyEquiv_coeff_apply]
  change (matPolyEquiv (matPolyEquiv.symm (Polynomial.map _ p))).coeff n r s = _
  rw [AlgEquiv.apply_symm_apply, Polynomial.coeff_map]
  rfl

lemma out_ext (p q : P) (h : ∀ i, out i p = out i q) : p = q := by
  apply Polynomial.ext; intro n
  funext i
  apply Matrix.ext; intro r s
  rw [← out_coeff, ← out_coeff, h i]

noncomputable def pack (p : Fin 3 → N) : P := (Polynomial.piEquiv (fun _ : Fin 3 => M)).symm (fun i => matPolyEquiv (p i))

lemma out_pack (p : Fin 3 → N) (i : Fin 3) : out i (pack p) = p i := by
  apply matPolyEquiv.injective
  change matPolyEquiv (matPolyEquiv.symm (Polynomial.piEquiv (fun _ : Fin 3 => M) (pack p) i)) = _
  rw [AlgEquiv.apply_symm_apply]
  exact congrFun ((Polynomial.piEquiv (fun _ : Fin 3 => M)).apply_symm_apply _) i

noncomputable def EE : N := !![1,0;0,0]
noncomputable def FF : N := !![0,0;0,1]
noncomputable def JJ : N := !![0,1;0,0]
noncomputable def KK : N := !![0,0;1,0]
noncomputable def U : N := !![1+X, X^2; -(X^2), 1-X+X^2-X^3]
noncomputable def V : N := !![1-X+X^2-X^3, -(X^2); X^2, 1+X]
noncomputable def jmat (a : K) : N := !![0,C a;0,0]

lemma uv : U * V = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [U,V,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma vu : V * U = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [U,V,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma e_conj_coeff (n : ℕ) (hn : n ≤ 1) (r s : Fin 2) :
    ((U*EE*V) r s).coeff n = (EE r s).coeff n := by
  have hh : n = 0 ∨ n = 1 := by omega
  rcases hh with rfl | rfl <;> fin_cases r <;> fin_cases s <;>
    simp [U,V,EE,Matrix.mul_apply,Fin.sum_univ_two, Polynomial.coeff_mul,
      Finset.Nat.antidiagonal_succ, Polynomial.coeff_one,
      Polynomial.X_pow_eq_monomial, Polynomial.coeff_monomial]

lemma twist_j_coeff (a : K) : ((U * jmat a * V) 0 1).coeff 1 = a + a := by
  simp [U,V,jmat,Matrix.mul_apply,Fin.sum_univ_two, Polynomial.coeff_mul,
    Finset.Nat.antidiagonal_succ, Polynomial.coeff_one, Polynomial.X_pow_eq_monomial, coeff_C]

lemma basic (x y : N) (hx : EE * x * FF = x) (hy : FF * y * EE = y)
    (hxy : x*y = EE) : ∃ a : K, a ≠ 0 ∧ x = jmat a := by
  have h00 := congrArg (fun z : N => z 0 0) hx
  have h10 := congrArg (fun z : N => z 1 0) hx
  have h11 := congrArg (fun z : N => z 1 1) hx
  have k00 := congrArg (fun z : N => z 0 0) hy
  have hh := congrArg (fun z : N => z 0 0) hxy
  simp [EE, FF, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h00 h10 h11 k00 hh
  rw [← h00, zero_mul, zero_add] at hh
  have hu : IsUnit (x 0 1) := IsUnit.of_mul_eq_one _ hh
  obtain ⟨a, ha, hCa⟩ := Polynomial.isUnit_iff.mp hu
  refine ⟨a, ha.ne_zero, ?_⟩
  apply Matrix.ext
  intro i k
  fin_cases i <;> fin_cases k <;> simp_all [jmat]

lemma complement : (1 : N) - EE = FF := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [EE, FF]

lemma twisted (x y : N) (hx : (U*EE*V) * x * (1-U*EE*V) = x)
    (hy : (1-U*EE*V) * y * (U*EE*V) = y) (hxy : x*y = U*EE*V) :
    ∃ a : K, a ≠ 0 ∧ x = U * jmat a * V := by
  have hF : 1 - U*EE*V = U*FF*V := by rw [← complement, mul_sub, sub_mul, mul_one, uv]
  rw [hF] at hx hy
  have hc (a b x : N) : V * ((U*a*V) * x * (U*b*V)) * U = a * (V*x*U) * b := by
    simp only [mul_assoc]
    rw [← mul_assoc V U, vu, one_mul]
    simp only [← mul_assoc, mul_one]
  obtain ⟨a, han, ha⟩ := basic (V*x*U) (V*y*U) (by
    rw [← hc, hx]) (by rw [← hc, hy]) (by
    calc (V*x*U) * (V*y*U) = V*(x*y)*U := by simp only [mul_assoc]; rw [← mul_assoc U V, uv, one_mul]
         _ = EE := by rw [hxy]; simp only [mul_assoc]; rw [← mul_assoc V U, vu, one_mul, mul_one])
  refine ⟨a, han, ?_⟩
  rw [← ha]
  simp only [mul_assoc]
  rw [← mul_assoc U V, uv, one_mul, mul_one]

noncomputable def flat (m : M) : R := (diag m).val

lemma out_flat (i : Fin 3) (m : M) : out i (flat m).val = m.map C := by
  apply matPolyEquiv.injective
  change matPolyEquiv (matPolyEquiv.symm (Polynomial.map _ (C (fun _ : Fin 3 => m)))) = _
  rw [AlgEquiv.apply_symm_apply, Polynomial.map_C, matPolyEquiv_map_C]
  rfl

noncomputable def block (i : Fin 3) : R →+* N := (out i).comp S.val.toRingHom

lemma block_ext {p q : R} (h : ∀ i, block i p = block i q) : p = q :=
  Subtype.ext (out_ext p.val q.val h)

noncomputable def f : R := flat !![1,0;0,0]
noncomputable def xx : R := flat !![0,1;0,0]
noncomputable def yy : R := flat !![0,0;1,0]

@[simp] lemma block_f (i : Fin 3) : block i f = EE := by
  change out i (flat _).val = _
  rw [out_flat]
  apply Matrix.ext; intro r s
  fin_cases r <;> fin_cases s <;> simp [EE]
@[simp] lemma block_x (i : Fin 3) : block i xx = JJ := by
  change out i (flat _).val = _
  rw [out_flat]
  apply Matrix.ext; intro r s
  fin_cases r <;> fin_cases s <;> simp [JJ]
@[simp] lemma block_y (i : Fin 3) : block i yy = KK := by
  change out i (flat _).val = _
  rw [out_flat]
  apply Matrix.ext; intro r s
  fin_cases r <;> fin_cases s <;> simp [KK]

noncomputable def target (i : Fin 3) : N := if i = 2 then U*EE*V else EE

lemma target_coeff (i : Fin 3) (n : ℕ) (hn : n ≤ 1) (r s : Fin 2) :
    (target i r s).coeff n = (EE r s).coeff n := by
  unfold target
  split
  · exact e_conj_coeff n hn r s
  · rfl

noncomputable def e : R := ⟨pack target, by
  change Good (pack target)
  constructor
  · intro i
    apply Matrix.ext; intro r s
    simp only [← out_coeff, out_pack, target_coeff _ _ (by omega : 0 ≤ 1)]
  · apply Matrix.ext; intro r s
    simp only [Matrix.add_apply, ← out_coeff, out_pack, target_coeff _ _ (by omega : 1 ≤ 1)]
    fin_cases r <;> fin_cases s <;> simp [EE, coeff_one]⟩

@[simp] lemma block_e (i : Fin 3) : block i e = target i := out_pack target i

lemma eid : e * e = e := by
  apply block_ext
  intro i
  simp only [map_mul, block_e, target]
  have he : EE * EE = EE := by
    apply Matrix.ext; intro r s
    fin_cases r <;> fin_cases s <;> simp [EE, Matrix.mul_apply, Fin.sum_univ_two]
  split
  · simp only [mul_assoc]
    rw [← mul_assoc V U, vu, one_mul, ← mul_assoc EE EE, he]
  · exact he

lemma project : (DirectSum.decompose G e 0 : R) = f := by
  change (parts e 0).val = f
  rw [parts_apply]
  apply Subtype.ext
  change monomial 0 (e.val.coeff 0) = monomial 0 (fun _ => !![1,0;0,0])
  apply congrArg (monomial 0)
  funext i
  apply Matrix.ext; intro r s
  rw [← out_coeff]
  change ((out i (pack target)) r s).coeff 0 = _
  rw [out_pack, target_coeff _ _ (by omega)]
  fin_cases r <;> fin_cases s <;> simp [EE]

def Link {T : Type*} [Ring T] (a : T) : Prop :=
  ∃ x y : T, a*x*(1-a) = x ∧ (1-a)*y*a = y ∧ x*y = a

lemma link_map {T W : Type*} [Ring T] [Ring W] (g : T →+* W) {a : T} (h : Link a) : Link (g a) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  exact ⟨g x, g y, by simpa using congrArg g hx, by simpa using congrArg g hy,
    by simpa using congrArg g hxy⟩

lemma link_f : Link f := by
  refine ⟨xx, yy, ?_, ?_, ?_⟩ <;> apply block_ext <;> intro i <;>
    simp only [map_mul, map_sub, map_one, block_f, block_x, block_y, complement] <;>
    apply Matrix.ext <;> intro r s <;> fin_cases r <;> fin_cases s <;>
    simp [EE, FF, JJ, KK, Matrix.mul_apply, Fin.sum_univ_two]

lemma not_link_e : ¬ Link e := by
  rintro ⟨x,y,hx,hy,hxy⟩
  have hmat (i : Fin 3) : target i * block i x * (1-target i) = block i x ∧
      (1-target i) * block i y * target i = block i y ∧ block i x * block i y = target i := by
    simpa only [map_mul, map_sub, map_one, block_e] using
      And.intro (congrArg (block i) hx) (And.intro (congrArg (block i) hy) (congrArg (block i) hxy))
  have hnorm (i : Fin 3) (hi : i ≠ 2) : ∃ a : K, a ≠ 0 ∧ block i x = jmat a := by
    obtain ⟨h1,h2,h3⟩ := hmat i
    simp only [target, if_neg hi, complement] at h1 h2 h3
    exact basic _ _ h1 h2 h3
  obtain ⟨a, _, ha⟩ := hnorm 0 (by decide)
  obtain ⟨b, _, hb⟩ := hnorm 1 (by decide)
  obtain ⟨h1,h2,h3⟩ := hmat 2
  simp only [target] at h1 h2 h3
  obtain ⟨c, hc, hh⟩ := twisted _ _ h1 h2 h3
  have hgood : Good x.val := x.property
  have hc1 := congrArg (fun m : M => m 0 1) hgood.2
  change x.val.coeff 1 2 0 1 = x.val.coeff 1 0 0 1 + x.val.coeff 1 1 0 1 at hc1
  rw [← out_coeff, ← out_coeff, ← out_coeff] at hc1
  change ((block 2 x) 0 1).coeff 1 = ((block 0 x) 0 1).coeff 1 + ((block 1 x) 0 1).coeff 1 at hc1
  rw [ha,hb,hh,twist_j_coeff] at hc1
  simp [jmat, ← two_mul, hc] at hc1

lemma obstruction {k T : Type} [Field k] [Ring T] [Algebra k T] {a b : T}
    (ha : ¬ Link a) (hb : Link b) (φ : T ≃ₐ[k] T) (hφ : φ a = b) : False := by
  apply ha
  have he := link_map φ.symm.toRingHom hb
  have he' : φ.symm b = a := by rw [← hφ, AlgEquiv.symm_apply_apply]
  exact he' ▸ he

noncomputable instance gGroup (i : ℕ) : AddCommGroup ↥(G i) :=
  @Submodule.addCommGroup K R inferInstance inferInstance Algebra.toModule (G i)
noncomputable instance gMod (i : ℕ) : Module K ↥(G i) := Submodule.module (G i)

lemma finite (i : ℕ) : FiniteDimensional K ↥(G i) := by
  let f : ↥(G i) →ₗ[K] (Fin 3 → Fin 2 → Fin 2 → K) := {
    toFun := fun p j r s => p.val.val.coeff i j r s
    map_add' := by
      intro p q
      funext j r s
      exact congrArg (fun m : A => m j r s) (coeff_add p.val.val q.val.val i)
    map_smul' := by
      intro a p
      funext j r s
      exact congrArg (fun m : A => m j r s) (coeff_smul a p.val.val i) }
  apply FiniteDimensional.of_injective f
  intro p q h
  apply Subtype.ext; apply Subtype.ext
  rw [← piece_eq i p, ← piece_eq i q]
  apply congrArg (monomial i)
  funext j
  apply Matrix.ext; intro r s
  exact congrArg (fun g : Fin 3 → Fin 2 → Fin 2 → K => g j r s) h
end GrCounter

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479788.main) := by
  intro h
  obtain ⟨φ, hp⟩ := @h GrCounter.K inferInstance inferInstance inferInstance GrCounter.R inferInstance inferInstance GrCounter.G GrCounter.grade GrCounter.finite GrCounter.gen GrCounter.e GrCounter.eid
  rw [GrCounter.project] at hp
  exact GrCounter.obstruction GrCounter.not_link_e GrCounter.link_f φ hp