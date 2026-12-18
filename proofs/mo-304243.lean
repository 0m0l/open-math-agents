import OMAStatements.S_mo_304243
import Mathlib
open OMA.S_mo_304243 Polynomial
private theorem twist {K A : Type} [Field K] [Ring A] [Algebra K A] {a : K} (i j : L a →ₐ[K] A) (y : A) (h : y * i (AdjoinRoot.root (poly a)) = j (AdjoinRoot.root (poly a)) * y) (t : L a) : y * i t = j t * y := by
  let B : Subalgebra K (L a) := { carrier := {r | y * i r = j r * y}, mul_mem' := by intro u v hu hv; change y * i u = j u * y at hu; change y * i v = j v * y at hv; change y * i (u*v) = j (u*v)*y; simp only [map_mul]; calc
                                                                                                                                                                                                 y * (i u * i v) = (y * i u) * i v := (mul_assoc ..).symm
                                                                                                                                                                                                 _ = j u * (y * i v) := by rw [hu, mul_assoc]
                                                                                                                                                                                                 _ = (j u * j v) * y := by rw [hv, mul_assoc], one_mem' := by simp, add_mem' := by intro u v hu hv; change y * i u = j u * y at hu; change y * i v = j v * y at hv; change y * i (u+v) = j (u+v)*y; simp [mul_add, add_mul, hu, hv], zero_mem' := by simp, algebraMap_mem' := by intro k; change y * i _ = j _ * y; simp only [AlgHom.commutes]; exact (Algebra.commutes k y).symm }
  let pb := AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero (by decide : 0 < 3) a)
  have ht : ⊤ ≤ B := by
    rw [← pb.adjoin_gen_eq_top, Algebra.adjoin_le_iff]; simpa [pb, AdjoinRoot.powerBasis_gen] using (show AdjoinRoot.root (poly a) ∈ B from h)
  exact ht (show t ∈ ⊤ from trivial)
theorem OMA.solution : type_of% @OMA.S_mo_304243.main := by 
  intro K A _ _ _ _ _ _ a b z x y ha hb hz hd H
  classical
  let r := AdjoinRoot.root (poly a)
  have pn : poly a ≠ 0 := X_pow_sub_C_ne_zero (by decide) a
  have mon : (poly a).Monic := monic_X_pow_sub_C a (by decide)
  let pb := AdjoinRoot.powerBasis pn
  have gen : pb.gen = r := AdjoinRoot.powerBasis_gen pn
  have mp : minpoly K pb.gen = poly a := by rw [gen, AdjoinRoot.minpoly_root pn, mon.leadingCoeff]; simp
  have r3 : r^3 = algebraMap K (L a) a := by have h := minpoly.aeval K pb.gen; rw [mp, gen] at h; rwa [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
  let lift (T : Type) [Ring T] [Algebra K T] (u : T) (hu : u^3 = algebraMap K T a) := pb.lift u (by rw [mp, map_sub, map_pow, aeval_X, aeval_C, hu, sub_self])
  have lr (T : Type) [Ring T] [Algebra K T] (u : T) (hu : u^3 = algebraMap K T a) : lift T u hu r = u := by rw [← gen]; apply PowerBasis.lift_gen
  constructor
  · intro hn
    have irr : Irreducible (poly a) := by
      apply irreducible_of_degree_le_three_of_not_isRoot
      · simp [poly, natDegree_X_pow_sub_C]
      · intro c hc; exact hn ⟨c, by simpa [IsRoot, poly, sub_eq_zero] using hc⟩
    refine ⟨irr, ?_⟩
    letI : Fact (Irreducible (poly a)) := ⟨irr⟩
    let q := algebraMap K (L a) z
    have q3 : q^3 = 1 := by simp [q, ← map_pow, hz.pow_eq_one]
    have u3 : (q*r)^3 = algebraMap K (L a) a := by rw [mul_pow, q3, one_mul, r3]
    have v3 : (q^2*r)^3 = algebraMap K (L a) a := by rw [mul_pow, ← pow_mul, Nat.mul_comm 2 3, pow_mul, q3, one_pow, one_mul, r3]
    let f := lift (L a) _ u3
    let g := lift (L a) _ v3
    have fr : f r = q*r := lr _ _ u3
    have gr : g r = q^2*r := lr _ _ v3
    have fq : f q = q := f.commutes z
    have gq : g q = q := g.commutes z
    let s := AlgEquiv.ofAlgHom f g (by apply AdjoinRoot.algHom_ext; change f (g r) = r; rw [gr, map_mul, map_pow, fq, fr, ← mul_assoc, ← pow_succ, q3, one_mul]) (by apply AdjoinRoot.algHom_ext; change g (f r) = r; rw [fr, map_mul, gq, gr, ← mul_assoc, ← pow_succ', q3, one_mul])
    let i := lift A x H.x3
    have ir : i r = x := lr _ _ H.x3
    refine ⟨s, i, fr, ir, i.toRingHom.injective, H.y3, ?_, ?_⟩
    · apply twist i (i.comp s.toAlgHom) y; change y*i r = i (f r)*y; rw [ir, fr, map_mul, ir, i.commutes]; exact H.comm
    · intro T _ _ j v hv ht
      have h1 : (j r)^3 = algebraMap K T a := by rw [← map_pow, r3, j.commutes]
      have h2 := ht r
      change v * j r = j (f r) * v at h2
      rw [fr, map_mul, j.commutes] at h2
      obtain ⟨m, hm, uniq⟩ := H.univ T (j r) v h1 hv h2
      have eqj : m.comp i = j := AdjoinRoot.algHom_ext (by change m (i r) = j r; rw [ir, hm.1])
      refine ⟨m, ⟨fun t => DFunLike.congr_fun eqj t, hm.2⟩, ?_⟩
      intro n hn; apply uniq; exact ⟨ir ▸ hn.1 r, hn.2⟩
  · rintro ⟨c, hc⟩
    let U : Matrix (Fin 3) (Fin 3) K := !![c,0,0;0,z*c,0;0,0,z^2*c]
    let V : Matrix (Fin 3) (Fin 3) K := !![0,1,0;0,0,1;b,0,0]
    have hz3 := hz.pow_eq_one
    have hu : U^3 = algebraMap K _ a := by ext i j; fin_cases i <;> fin_cases j <;> simp [U, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply] <;> ring_nf at * <;> grind
    have hv : V^3 = algebraMap K _ b := by ext i j; fin_cases i <;> fin_cases j <;> simp [V, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    have huv : V*U = algebraMap K _ z*U*V := by ext i j; fin_cases i <;> fin_cases j <;> simp [U,V, Matrix.mul_apply, Fin.sum_univ_three, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply] <;> grind
    obtain ⟨m, -, -⟩ := H.univ _ U V hu hv huv
    have inj := m.toRingHom.injective
    have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := m.toLinearMap) (by simpa [Module.finrank_matrix] using hd)).mp inj
    exact ⟨AlgEquiv.ofBijective m ⟨inj,sur⟩⟩
