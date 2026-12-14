import OMAStatements.S_mo_385780

/-!
Proof for `mo-385780`: a ring isomorphic to its opposite without any involution.

We take `R = (ZMod 3)⁵` (elements `(c, x, y, z₁, z₂)`) representing the 5-dimensional
unital `𝔽₃`-algebra `𝔽₃ · 1 ⊕ span{e₁, e₂} ⊕ span{w₁, w₂}` with `J³ = 0` and
  `e₁ * e₁ = w₁`, `e₁ * e₂ = 0`, `e₂ * e₁ = w₂`, `e₂ * e₂ = w₁ + w₂`.
1. The map `φ(c, x, y, z₁, z₂) = (c, y, -x, z₁, z₁ - z₂)` is a ring isomorphism `R ≃+* Rᵐᵒᵖ`
   (of order 4).
2. Any involutive anti-automorphism `g` of `R` preserves `J = {r | r³ = 0}` and `W = J²`
   (spanned by `w₁ = e₁ * e₁` and `w₂ = e₂ * e₁`). Letting `g(e₁) = (0, a, c, *, *)` and
   `g(e₂) = (0, b, d, *, *)`, the relations `g² = id`, `g(e₂) * g(e₁) = 0`, and
   `g(e₂) * g(e₂) = g(e₁) * g(e₁) + g(e₁) * g(e₂)` force a system of equations in
   `(a, b, c, d) ∈ (ZMod 3)⁴` with no solution (checked over all 81 tuples).
-/

namespace OMA_mo_385780

private structure R where
  c : ZMod 3
  x : ZMod 3
  y : ZMod 3
  z₁ : ZMod 3
  z₂ : ZMod 3

private lemma R.ext {r s : R} (hc : r.c = s.c) (hx : r.x = s.x) (hy : r.y = s.y)
    (hz1 : r.z₁ = s.z₁) (hz2 : r.z₂ = s.z₂) : r = s := by
  cases r; cases s; subst hc hx hy hz1 hz2; rfl

private def addR (r s : R) : R :=
  ⟨r.c + s.c, r.x + s.x, r.y + s.y, r.z₁ + s.z₁, r.z₂ + s.z₂⟩

private def negR (r : R) : R :=
  ⟨-r.c, -r.x, -r.y, -r.z₁, -r.z₂⟩

private def zeroR : R := ⟨0, 0, 0, 0, 0⟩
private def oneR : R := ⟨1, 0, 0, 0, 0⟩

private def mulR (r s : R) : R :=
  ⟨r.c * s.c,
   r.c * s.x + r.x * s.c,
   r.c * s.y + r.y * s.c,
   r.c * s.z₁ + r.z₁ * s.c + (r.x * s.x + r.y * s.y),
   r.c * s.z₂ + r.z₂ * s.c + (r.y * s.x + r.y * s.y)⟩

private instance : Zero R := ⟨zeroR⟩
private instance : One R := ⟨oneR⟩
private instance : Add R := ⟨addR⟩
private instance : Neg R := ⟨negR⟩
private instance : Mul R := ⟨mulR⟩

private instance instRingR : Ring R where
  add := addR
  add_assoc a b c := by apply R.ext <;> exact add_assoc _ _ _
  zero := zeroR
  zero_add a := by apply R.ext <;> exact zero_add _
  add_zero a := by apply R.ext <;> exact add_zero _
  nsmul := nsmulRec
  neg := negR
  zsmul := zsmulRec
  neg_add_cancel a := by apply R.ext <;> exact neg_add_cancel _
  add_comm a b := by apply R.ext <;> exact add_comm _ _
  mul := mulR
  left_distrib a b c := by
    apply R.ext
    · change (mulR a (addR b c)).c = (addR (mulR a b) (mulR a c)).c; simp only [mulR, addR]; ring
    · change (mulR a (addR b c)).x = (addR (mulR a b) (mulR a c)).x; simp only [mulR, addR]; ring
    · change (mulR a (addR b c)).y = (addR (mulR a b) (mulR a c)).y; simp only [mulR, addR]; ring
    · change (mulR a (addR b c)).z₁ = (addR (mulR a b) (mulR a c)).z₁; simp only [mulR, addR]; ring
    · change (mulR a (addR b c)).z₂ = (addR (mulR a b) (mulR a c)).z₂; simp only [mulR, addR]; ring
  right_distrib a b c := by
    apply R.ext
    · change (mulR (addR a b) c).c = (addR (mulR a c) (mulR b c)).c; simp only [mulR, addR]; ring
    · change (mulR (addR a b) c).x = (addR (mulR a c) (mulR b c)).x; simp only [mulR, addR]; ring
    · change (mulR (addR a b) c).y = (addR (mulR a c) (mulR b c)).y; simp only [mulR, addR]; ring
    · change (mulR (addR a b) c).z₁ = (addR (mulR a c) (mulR b c)).z₁; simp only [mulR, addR]; ring
    · change (mulR (addR a b) c).z₂ = (addR (mulR a c) (mulR b c)).z₂; simp only [mulR, addR]; ring
  zero_mul a := by
    apply R.ext
    · change (mulR zeroR a).c = zeroR.c; simp [mulR, zeroR]
    · change (mulR zeroR a).x = zeroR.x; simp [mulR, zeroR]
    · change (mulR zeroR a).y = zeroR.y; simp [mulR, zeroR]
    · change (mulR zeroR a).z₁ = zeroR.z₁; simp [mulR, zeroR]
    · change (mulR zeroR a).z₂ = zeroR.z₂; simp [mulR, zeroR]
  mul_zero a := by
    apply R.ext
    · change (mulR a zeroR).c = zeroR.c; simp [mulR, zeroR]
    · change (mulR a zeroR).x = zeroR.x; simp [mulR, zeroR]
    · change (mulR a zeroR).y = zeroR.y; simp [mulR, zeroR]
    · change (mulR a zeroR).z₁ = zeroR.z₁; simp [mulR, zeroR]
    · change (mulR a zeroR).z₂ = zeroR.z₂; simp [mulR, zeroR]
  mul_assoc a b c := by
    apply R.ext
    · change (mulR (mulR a b) c).c = (mulR a (mulR b c)).c; simp only [mulR]; ring
    · change (mulR (mulR a b) c).x = (mulR a (mulR b c)).x; simp only [mulR]; ring
    · change (mulR (mulR a b) c).y = (mulR a (mulR b c)).y; simp only [mulR]; ring
    · change (mulR (mulR a b) c).z₁ = (mulR a (mulR b c)).z₁; simp only [mulR]; ring
    · change (mulR (mulR a b) c).z₂ = (mulR a (mulR b c)).z₂; simp only [mulR]; ring
  one := oneR
  one_mul a := by
    apply R.ext
    · change (mulR oneR a).c = a.c; simp [mulR, oneR]
    · change (mulR oneR a).x = a.x; simp [mulR, oneR]
    · change (mulR oneR a).y = a.y; simp [mulR, oneR]
    · change (mulR oneR a).z₁ = a.z₁; simp [mulR, oneR]
    · change (mulR oneR a).z₂ = a.z₂; simp [mulR, oneR]
  mul_one a := by
    apply R.ext
    · change (mulR a oneR).c = a.c; simp [mulR, oneR]
    · change (mulR a oneR).x = a.x; simp [mulR, oneR]
    · change (mulR a oneR).y = a.y; simp [mulR, oneR]
    · change (mulR a oneR).z₁ = a.z₁; simp [mulR, oneR]
    · change (mulR a oneR).z₂ = a.z₂; simp [mulR, oneR]

private def phiFun (r : R) : R := ⟨r.c, r.y, -r.x, r.z₁, r.z₁ - r.z₂⟩
private def phiInv (r : R) : R := ⟨r.c, -r.y, r.x, r.z₁, r.z₁ - r.z₂⟩

private def antiIso : R ≃+* Rᵐᵒᵖ where
  toFun r := MulOpposite.op (phiFun r)
  invFun r := phiInv (MulOpposite.unop r)
  left_inv r := by
    simp only [MulOpposite.unop_op]
    apply R.ext <;> simp [phiFun, phiInv]
  right_inv r := by
    refine MulOpposite.unop_injective ?_
    simp only [MulOpposite.unop_op]
    apply R.ext <;> simp [phiFun, phiInv]
  map_mul' r s := by
    rw [← MulOpposite.op_mul]
    congr 1
    change phiFun (mulR r s) = mulR (phiFun s) (phiFun r)
    apply R.ext <;> simp [phiFun, mulR] <;> ring
  map_add' r s := by
    rw [← MulOpposite.op_add]
    congr 1
    change phiFun (addR r s) = addR (phiFun r) (phiFun s)
    apply R.ext <;> simp [phiFun, addR] <;> ring

private def e₁ : R := ⟨0, 1, 0, 0, 0⟩
private def e₂ : R := ⟨0, 0, 1, 0, 0⟩
private def w₁ : R := ⟨0, 0, 0, 1, 0⟩
private def w₂ : R := ⟨0, 0, 0, 0, 1⟩

private def smul3 (k : ZMod 3) (r : R) : R :=
  ⟨k * r.c, k * r.x, k * r.y, k * r.z₁, k * r.z₂⟩

private lemma map_smul3 (g : R → R) (h0 : g 0 = 0) (hadd : ∀ r s, g (r + s) = g r + g s)
    (k : ZMod 3) (r : R) : g (smul3 k r) = smul3 k (g r) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases hk with rfl | rfl | rfl
  · have h1 : smul3 0 r = 0 := by apply R.ext <;> (simp [smul3]; rfl)
    have h2 : smul3 0 (g r) = 0 := by apply R.ext <;> (simp [smul3]; rfl)
    rw [h1, h2, h0]
  · have h1 : smul3 1 r = r := by apply R.ext <;> simp [smul3]
    have h2 : smul3 1 (g r) = g r := by apply R.ext <;> simp [smul3]
    rw [h1, h2]
  · have h1 : smul3 2 r = r + r := by
      apply R.ext <;> change (2 : ZMod 3) * _ = _ + _ <;> ring
    have h2 : smul3 2 (g r) = g r + g r := by
      apply R.ext <;> change (2 : ZMod 3) * _ = _ + _ <;> ring
    rw [h1, h2, hadd]

private lemma cube_c (r : R) : (r ^ 3).c = r.c ^ 3 := by
  have h : r ^ 3 = r * r * r := by rw [pow_succ, pow_succ, pow_one]
  rw [h]
  change (mulR (mulR r r) r).c = r.c ^ 3
  simp only [mulR]
  ring

private lemma c_eq_zero_of_cube_zero {r : R} (h : r ^ 3 = 0) : r.c = 0 := by
  have hc : r.c ^ 3 = 0 := by
    rw [← cube_c r, h]
    rfl
  generalize r.c = k at hc
  revert k hc
  decide

private lemma no_involution_tuples (a b c d : ZMod 3)
    (h1 : b * a + d * c = 0) (h2 : d * a + d * c = 0)
    (h3 : b * b + d * d = (a * a + c * c) + (a * b + c * d))
    (h4 : d * b + d * d = (c * a + c * c) + (c * b + c * d))
    (h5 : a * a + c * b = 1) (h6 : a * c + c * d = 0)
    (h7 : b * a + d * b = 0) (h8 : b * c + d * d = 1) : False := by
  revert a b c d
  decide

private lemma no_involution :
    ¬ ∃ f : R ≃+* Rᵐᵒᵖ, Function.Involutive (fun x : R => MulOpposite.unop (f x)) := by
  rintro ⟨f, hinv⟩
  let g : R → R := fun r => MulOpposite.unop (f r)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_add : ∀ r s, g (r + s) = g r + g s := fun r s => by
    simp [g, map_add]
  have hg_mul : ∀ r s, g (r * s) = g s * g r := fun r s => by
    simp [g, map_mul]
  have hg_smul : ∀ k r, g (smul3 k r) = smul3 k (g r) := map_smul3 g hg0 hg_add
  have hg_cube : ∀ r, g (r ^ 3) = (g r) ^ 3 := fun r => by
    have h1 : r ^ 3 = r * r * r := by rw [pow_succ, pow_succ, pow_one]
    have h2 : (g r) ^ 3 = g r * g r * g r := by rw [pow_succ, pow_succ, pow_one]
    rw [h1, h2, hg_mul, hg_mul, mul_assoc]
  have he1_cube : e₁ ^ 3 = 0 := by
    have h : e₁ ^ 3 = e₁ * e₁ * e₁ := by rw [pow_succ, pow_succ, pow_one]
    rw [h]
    apply R.ext <;> rfl
  have he2_cube : e₂ ^ 3 = 0 := by
    have h : e₂ ^ 3 = e₂ * e₂ * e₂ := by rw [pow_succ, pow_succ, pow_one]
    rw [h]
    apply R.ext <;> rfl
  have hge1_c : (g e₁).c = 0 := c_eq_zero_of_cube_zero (by rw [← hg_cube, he1_cube, hg0])
  have hge2_c : (g e₂).c = 0 := c_eq_zero_of_cube_zero (by rw [← hg_cube, he2_cube, hg0])
  set a : ZMod 3 := (g e₁).x
  set c : ZMod 3 := (g e₁).y
  set b : ZMod 3 := (g e₂).x
  set d : ZMod 3 := (g e₂).y
  -- Relations on products of e₁, e₂
  have he1e1 : e₁ * e₁ = w₁ := by apply R.ext <;> rfl
  have he1e2 : e₁ * e₂ = 0 := by apply R.ext <;> rfl
  have he2e1 : e₂ * e₁ = w₂ := by apply R.ext <;> rfl
  have he2e2 : e₂ * e₂ = w₁ + w₂ := by apply R.ext <;> rfl
  -- g w₁ and g w₂ have x = y = 0
  have hgw1 : g w₁ = g e₁ * g e₁ := by rw [← he1e1, hg_mul]
  have hgw2 : g w₂ = g e₁ * g e₂ := by rw [← he2e1, hg_mul]
  have hgw1_x : (g w₁).x = 0 := by rw [hgw1]; change (mulR (g e₁) (g e₁)).x = 0; simp [mulR, hge1_c]
  have hgw1_y : (g w₁).y = 0 := by rw [hgw1]; change (mulR (g e₁) (g e₁)).y = 0; simp [mulR, hge1_c]
  have hgw2_x : (g w₂).x = 0 := by rw [hgw2]; change (mulR (g e₁) (g e₂)).x = 0; simp [mulR, hge1_c, hge2_c]
  have hgw2_y : (g w₂).y = 0 := by rw [hgw2]; change (mulR (g e₁) (g e₂)).y = 0; simp [mulR, hge1_c, hge2_c]
  -- Product equations
  have hprod0 : g e₂ * g e₁ = 0 := by rw [← hg_mul, he1e2, hg0]
  have h1 : b * a + d * c = 0 := by
    have := congrArg R.z₁ hprod0
    change (mulR (g e₂) (g e₁)).z₁ = 0 at this
    simpa [mulR, hge1_c, hge2_c, a, b, c, d] using this
  have h2 : d * a + d * c = 0 := by
    have := congrArg R.z₂ hprod0
    change (mulR (g e₂) (g e₁)).z₂ = 0 at this
    simpa [mulR, hge1_c, hge2_c, a, b, c, d] using this
  have hprod2 : g e₂ * g e₂ = g e₁ * g e₁ + g e₁ * g e₂ := by
    rw [← hg_mul, he2e2, hg_add, hgw1, hgw2]
  have h3 : b * b + d * d = (a * a + c * c) + (a * b + c * d) := by
    have := congrArg R.z₁ hprod2
    change (mulR (g e₂) (g e₂)).z₁ = (addR (mulR (g e₁) (g e₁)) (mulR (g e₁) (g e₂))).z₁ at this
    simpa [mulR, addR, hge1_c, hge2_c, a, b, c, d] using this
  have h4 : d * b + d * d = (c * a + c * c) + (c * b + c * d) := by
    have := congrArg R.z₂ hprod2
    change (mulR (g e₂) (g e₂)).z₂ = (addR (mulR (g e₁) (g e₁)) (mulR (g e₁) (g e₂))).z₂ at this
    simpa [mulR, addR, hge1_c, hge2_c, a, b, c, d] using this
  -- Involution equations g(g(e₁)) = e₁ and g(g(e₂)) = e₂
  have hdecomp1 : g e₁ = smul3 a e₁ + smul3 c e₂ + smul3 (g e₁).z₁ w₁ + smul3 (g e₁).z₂ w₂ := by
    apply R.ext
    · change (g e₁).c = (addR (addR (addR (smul3 a e₁) (smul3 c e₂)) (smul3 (g e₁).z₁ w₁)) (smul3 (g e₁).z₂ w₂)).c
      rw [hge1_c]; simp [addR, smul3, e₁, e₂, w₁, w₂]
    · change (g e₁).x = (addR (addR (addR (smul3 a e₁) (smul3 c e₂)) (smul3 (g e₁).z₁ w₁)) (smul3 (g e₁).z₂ w₂)).x
      simp [addR, smul3, e₁, e₂, w₁, w₂, a]
    · change (g e₁).y = (addR (addR (addR (smul3 a e₁) (smul3 c e₂)) (smul3 (g e₁).z₁ w₁)) (smul3 (g e₁).z₂ w₂)).y
      simp [addR, smul3, e₁, e₂, w₁, w₂, c]
    · change (g e₁).z₁ = (addR (addR (addR (smul3 a e₁) (smul3 c e₂)) (smul3 (g e₁).z₁ w₁)) (smul3 (g e₁).z₂ w₂)).z₁
      simp [addR, smul3, e₁, e₂, w₁, w₂]
    · change (g e₁).z₂ = (addR (addR (addR (smul3 a e₁) (smul3 c e₂)) (smul3 (g e₁).z₁ w₁)) (smul3 (g e₁).z₂ w₂)).z₂
      simp [addR, smul3, e₁, e₂, w₁, w₂]
  have hdecomp2 : g e₂ = smul3 b e₁ + smul3 d e₂ + smul3 (g e₂).z₁ w₁ + smul3 (g e₂).z₂ w₂ := by
    apply R.ext
    · change (g e₂).c = (addR (addR (addR (smul3 b e₁) (smul3 d e₂)) (smul3 (g e₂).z₁ w₁)) (smul3 (g e₂).z₂ w₂)).c
      rw [hge2_c]; simp [addR, smul3, e₁, e₂, w₁, w₂]
    · change (g e₂).x = (addR (addR (addR (smul3 b e₁) (smul3 d e₂)) (smul3 (g e₂).z₁ w₁)) (smul3 (g e₂).z₂ w₂)).x
      simp [addR, smul3, e₁, e₂, w₁, w₂, b]
    · change (g e₂).y = (addR (addR (addR (smul3 b e₁) (smul3 d e₂)) (smul3 (g e₂).z₁ w₁)) (smul3 (g e₂).z₂ w₂)).y
      simp [addR, smul3, e₁, e₂, w₁, w₂, d]
    · change (g e₂).z₁ = (addR (addR (addR (smul3 b e₁) (smul3 d e₂)) (smul3 (g e₂).z₁ w₁)) (smul3 (g e₂).z₂ w₂)).z₁
      simp [addR, smul3, e₁, e₂, w₁, w₂]
    · change (g e₂).z₂ = (addR (addR (addR (smul3 b e₁) (smul3 d e₂)) (smul3 (g e₂).z₁ w₁)) (smul3 (g e₂).z₂ w₂)).z₂
      simp [addR, smul3, e₁, e₂, w₁, w₂]
  have hgg1 : g (g e₁) = e₁ := hinv e₁
  have hgg2 : g (g e₂) = e₂ := hinv e₂
  rw [hdecomp1, hg_add, hg_add, hg_add, hg_smul, hg_smul, hg_smul, hg_smul] at hgg1
  rw [hdecomp2, hg_add, hg_add, hg_add, hg_smul, hg_smul, hg_smul, hg_smul] at hgg2
  have h5 : a * a + c * b = 1 := by
    have := congrArg R.x hgg1
    change (addR (addR (addR (smul3 a (g e₁)) (smul3 c (g e₂))) (smul3 (g e₁).z₁ (g w₁))) (smul3 (g e₁).z₂ (g w₂))).x = 1 at this
    simpa [addR, smul3, hgw1_x, hgw2_x, a, b] using this
  have h6 : a * c + c * d = 0 := by
    have := congrArg R.y hgg1
    change (addR (addR (addR (smul3 a (g e₁)) (smul3 c (g e₂))) (smul3 (g e₁).z₁ (g w₁))) (smul3 (g e₁).z₂ (g w₂))).y = 0 at this
    simpa [addR, smul3, hgw1_y, hgw2_y, c, d] using this
  have h7 : b * a + d * b = 0 := by
    have := congrArg R.x hgg2
    change (addR (addR (addR (smul3 b (g e₁)) (smul3 d (g e₂))) (smul3 (g e₂).z₁ (g w₁))) (smul3 (g e₂).z₂ (g w₂))).x = 0 at this
    simpa [addR, smul3, hgw1_x, hgw2_x, a, b] using this
  have h8 : b * c + d * d = 1 := by
    have := congrArg R.y hgg2
    change (addR (addR (addR (smul3 b (g e₁)) (smul3 d (g e₂))) (smul3 (g e₂).z₁ (g w₁))) (smul3 (g e₂).z₂ (g w₂))).y = 1 at this
    simpa [addR, smul3, hgw1_y, hgw2_y, c, d] using this
  exact no_involution_tuples a b c d h1 h2 h3 h4 h5 h6 h7 h8

end OMA_mo_385780

theorem OMA.solution : type_of% @OMA.S_mo_385780.main :=
  ⟨OMA_mo_385780.R, OMA_mo_385780.instRingR, ⟨OMA_mo_385780.antiIso⟩, OMA_mo_385780.no_involution⟩
